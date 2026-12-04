(* The abstract domain of Sparche (SparcheSem): the paths into a value of a
   type, smashed locations (a root and a path), abstract locations, values
   and the memory. *)

open Sparrow_cil
open BasicDom

(* ********************** *
 * Paths                  *
 * ********************** *)

(* The common initial sequence rule: the fields of a struct that begin like
   one of the given structs (-cis) are the given struct's fields.  A field of
   a struct S is identified with the field at the same position of such a
   struct R when it and the fields before it have the types of R's
   (attributes aside); the identified fields of S are a (possibly partial)
   prefix of R's.  A field location is named by the struct and the field it
   is identified with ([canon]), through a table made once: by default, or
   for a struct no field of which is identified, the struct and the field
   themselves.  (sparrow-sem-v3 c90eaa9: a field may be shared by several
   structs.) *)
module Cis = struct
  (* struct key -> its field name -> the struct and field name it is *)
  let table : (int, (string, string * string) Hashtbl.t) Hashtbl.t =
    Hashtbl.create 64

  let active = ref false

  let init (file : file) names =
    Hashtbl.reset table;
    active := false;
    let comps =
      List.filter_map
        (function GCompTag (ci, _) when ci.cstruct -> Some ci | _ -> None)
        file.globals
    in
    let tsig t = typeSigWithAttrs (fun _ -> []) t in
    List.iter
      (fun name ->
        match List.find_opt (fun ci -> ci.cname = name) comps with
        | None -> prerr_endline ("-cis: no struct " ^ name)
        | Some r ->
            List.iter
              (fun (s : compinfo) ->
                let rec prefix sf rf =
                  match (sf, rf) with
                  | (f : fieldinfo) :: sf, (g : fieldinfo) :: rf
                    when tsig f.ftype = tsig g.ftype && f.fbitfield = g.fbitfield
                    ->
                      (f.fname, (r.cname, g.fname)) :: prefix sf rf
                  | _ -> []
                in
                if s.ckey <> r.ckey && not (Hashtbl.mem table s.ckey) then
                  match prefix s.cfields r.cfields with
                  | [] -> ()
                  | fields ->
                      let t = Hashtbl.create 4 in
                      List.iter (fun (f, c) -> Hashtbl.replace t f c) fields;
                      Hashtbl.replace table s.ckey t;
                      active := true)
              comps)
      names;
    Hashtbl.length table

  (* the struct and field name of the location of field [f] of [ci] *)
  let canon (ci : compinfo) f =
    if not !active then (ci.cname, f)
    else
      match Hashtbl.find_opt table ci.ckey with
      | None -> (ci.cname, f)
      | Some t -> (
          match Hashtbl.find_opt t f with Some c -> c | None -> (ci.cname, f))
end

(* A path into a value, from the outside in: the fields (named by their
   structure and their name, Cis.canon) and the elements of the arrays it
   goes through *)
module Path = struct
  type step = Field of string * string | Elem
  type t = step list

  let step_to_string = function Field (_, f) -> "." ^ f | Elem -> "[*]"
  let to_string p = String.concat "" (List.map step_to_string p)
  let memo : (int, t list) Hashtbl.t = Hashtbl.create 64

  (* the paths of the scalar parts of a value of a type *)
  let rec scalars typ =
    match unrollType typ with
    | TComp (ci, _) -> (
        match Hashtbl.find_opt memo ci.ckey with
        | Some paths -> paths
        | None ->
            let paths =
              List.concat_map
                (fun fi ->
                  let c, f = Cis.canon ci fi.fname in
                  List.map (fun p -> Field (c, f) :: p) (scalars fi.ftype))
                ci.cfields
            in
            Hashtbl.add memo ci.ckey paths;
            paths)
    | TArray (t, _, _) -> List.map (fun p -> Elem :: p) (scalars t)
    | TVoid _ | TFun _ -> []
    | _ -> [ [] ]
end

(* ********************** *
 * Smashed locations      *
 * ********************** *)

module Loc = struct
  type root =
    | GVar of string
    | LVar of InterCfg.pid * string
    | Ret of InterCfg.pid
    | Site of Node.t
    | Lit of Node.t * string (* a string literal at a node *)
    | Reach
    | Dump of Node.t

  (* a root and a path into its value *)
  type t = { root : root; path : Path.t }

  let compare = compare
  let of_root r = { root = r; path = [] }
  let root l = l.root

  (* the location of a path into the value at [l] *)
  let extend l p = { l with path = l.path @ p }

  (* the elements of an array: the location's path ends in [Elem] *)
  let is_elem l =
    match List.rev l.path with Path.Elem :: _ -> true | _ -> false

  (* the number of slots *)
  let slots l =
    (match l.root with Site _ -> 1 | _ -> 0)
    + List.length (List.filter (( = ) Path.Elem) l.path)

  let string_of_root = function
    | GVar x -> x
    | LVar (p, x) -> p ^ ":" ^ x
    | Ret p -> p ^ ":@ret"
    | Site n -> "@" ^ Node.to_string n
    | Lit (n, str) -> Printf.sprintf "%S@%s" str (Node.to_string n)
    | Reach -> "@reach"
    | Dump n -> "@dump" ^ Node.to_string n

  let to_string l = string_of_root l.root ^ Path.to_string l.path
  let pp fmt l = Format.pp_print_string fmt (to_string l)
  let reach = of_root Reach
  let dump c = of_root (Dump c)
  let ret p = of_root (Ret p)
end

module LocMap = Map.Make (Loc)

(* ********************** *
 * Abstract locations     *
 * ********************** *)

(* A tuple with a bot slot is bot, and is not bound. *)
module Ptr = struct
  type t = Itv.t list LocMap.t

  let bot = LocMap.empty
  let is_bot = LocMap.is_empty
  let tuple slots = if List.exists Itv.is_bot slots then None else Some slots

  let singleton l slots =
    match tuple slots with Some s -> LocMap.singleton l s | None -> bot

  let var l = LocMap.singleton l []
  let join = LocMap.union (fun _ a b -> Some (List.map2 Itv.join a b))
  let widen = LocMap.union (fun _ a b -> Some (List.map2 Itv.widen a b))

  let meet =
    LocMap.merge (fun _ a b ->
        match (a, b) with
        | Some a, Some b -> tuple (List.map2 Itv.meet a b)
        | _ -> None)

  let narrow =
    LocMap.merge (fun _ a b ->
        match (a, b) with
        | Some a, Some b -> tuple (List.map2 Itv.narrow a b)
        | _, b -> b)

  let le a b =
    LocMap.for_all
      (fun l s ->
        match LocMap.find_opt l b with
        | Some s' -> List.for_all2 Itv.le s s'
        | None -> false)
      a

  let eq = LocMap.equal (List.equal Itv.eq)
  let compare = LocMap.compare (List.compare Itv.compare)
  let fold_keys f p acc = LocMap.fold (fun l _ acc -> f l acc) p acc
  let single p = if LocMap.cardinal p = 1 then Some (LocMap.choose p) else None

  let to_string p =
    "{"
    ^ String.concat ", "
        (LocMap.fold
           (fun l s acc ->
             (Loc.to_string l
             ^
             if s = [] then ""
             else "(" ^ String.concat "," (List.map Itv.to_string s) ^ ")")
             :: acc)
           p [])
    ^ "}"

  let map_keys f p = LocMap.fold (fun l s -> LocMap.add (f l) s) p bot

  (* L.phi *)
  let field comp fld = map_keys (fun l -> Loc.extend l [ Path.Field (comp, fld) ])

  (* L[0], or L[z] for an indexing lvalue *)
  let index z p =
    LocMap.fold
      (fun l s acc ->
        match tuple (s @ [ z ]) with
        | Some s -> LocMap.add (Loc.extend l [ Path.Elem ]) s acc
        | None -> acc)
      p bot

  let decay = index Itv.zero

  let split_last s =
    match List.rev s with
    | last :: rest -> (List.rev rest, last)
    | [] -> invalid_arg "split_last"

  (* L +p z: the last index slot of the array elements; the others go *)
  let shift p z =
    LocMap.fold
      (fun l s acc ->
        if not (Loc.is_elem l) then acc
        else
          let t, last = split_last s in
          match tuple (t @ [ Itv.plus last z ]) with
          | Some s -> LocMap.add l s acc
          | None -> acc)
      p bot

  (* L1 -pp L2 *)
  let diff p1 p2 =
    LocMap.fold
      (fun l s acc ->
        match LocMap.find_opt l p2 with
        | Some s' when Loc.is_elem l ->
            Itv.join acc (Itv.minus (snd (split_last s)) (snd (split_last s')))
        | _ -> acc)
      p1 Itv.bot
end

(* ********************** *
 * Abstract values        *
 * ********************** *)

module SMap = Map.Make (String)

module Val = struct
  type t = {
    int : Itv.t;
    ptr : Ptr.t;
    fn : PowProc.t;
    str : Ptr.t SMap.t; (* struct name -> its locations *)
  }

  let bot = { int = Itv.bot; ptr = Ptr.bot; fn = PowProc.bot; str = SMap.empty }

  let str_op f =
    SMap.merge (fun _ a b ->
        match (a, b) with
        | Some a, Some b ->
            let p = f a b in
            if Ptr.is_bot p then None else Some p
        | Some a, None -> Some (f a Ptr.bot)
        | None, Some b -> Some (f Ptr.bot b)
        | None, None -> None)

  let lift ip pp fp a b =
    {
      int = ip a.int b.int;
      ptr = pp a.ptr b.ptr;
      fn = fp a.fn b.fn;
      str =
        str_op pp a.str b.str |> SMap.filter (fun _ p -> not (Ptr.is_bot p));
    }

  let join = lift Itv.join Ptr.join PowProc.join
  let widen = lift Itv.widen Ptr.widen PowProc.join
  let meet = lift Itv.meet Ptr.meet PowProc.meet
  let narrow = lift Itv.narrow Ptr.narrow PowProc.meet

  let le a b =
    Itv.le a.int b.int && Ptr.le a.ptr b.ptr && PowProc.le a.fn b.fn
    && SMap.for_all
         (fun s p ->
           match SMap.find_opt s b.str with
           | Some p' -> Ptr.le p p'
           | None -> Ptr.is_bot p)
         a.str

  let eq a b =
    Itv.eq a.int b.int && Ptr.eq a.ptr b.ptr && PowProc.eq a.fn b.fn
    && SMap.equal Ptr.eq a.str b.str

  let compare a b =
    let c = Itv.compare a.int b.int in
    if c <> 0 then c
    else
      let c = Ptr.compare a.ptr b.ptr in
      if c <> 0 then c
      else
        let c = PowProc.compare a.fn b.fn in
        if c <> 0 then c else SMap.compare Ptr.compare a.str b.str

  let to_string v =
    let parts =
      (if Itv.is_bot v.int then [] else [ Itv.to_string v.int ])
      @ (if Ptr.is_bot v.ptr then [] else [ "&" ^ Ptr.to_string v.ptr ])
      @ (if PowProc.is_empty v.fn then [] else [ PowProc.to_string v.fn ])
      @ SMap.fold (fun s p acc -> (s ^ "@" ^ Ptr.to_string p) :: acc) v.str []
    in
    if parts = [] then "bot" else String.concat " | " parts

  let pp fmt v = Format.pp_print_string fmt (to_string v)
  let of_int i = { bot with int = i }
  let of_ptr p = { bot with ptr = p }
  let of_fn f = { bot with fn = f }
  let of_str s p = if Ptr.is_bot p then bot else { bot with str = SMap.singleton s p }

  let str_of s v =
    match SMap.find_opt s v.str with Some p -> p | None -> Ptr.bot

  let may_ptr v = not (Ptr.is_bot v.ptr && PowProc.is_empty v.fn)
  let one = of_int Itv.one
  let reachable v = not (Itv.is_bot v.int)
end

module Raw = MapDom.MakeCPO (Loc) (Val)
module Dom = InstrumentedMem.Make (Raw)
module Spec = Spec.Make (Dom)
