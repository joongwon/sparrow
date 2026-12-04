(* Sparche (pronounced "spark"): the archetype of sparse analysis, from which
   analyzers for other languages are to be derived; here on the sparse
   analysis framework for C.

   The abstract semantics is that of "A New Abstract Semantics for Sparrow"
   (sparrow-sem-v3, revision 2d59762), on the IR of Sparche (IrProgram):

   - Smashed locations [Loc]: roots (globals [x], locals [x_f], return
     variables [ret_f], allocation sites [a]) extended by fields and [[*]].
     The integer domain is the interval domain [Itv].
   - Abstract locations [Ptr]: for each smashed location a tuple of intervals,
     one per slot (the size slot of an allocation site, then one index slot
     per [[*]]).
   - Values [Val]: integers x locations x procedures x struct values.
   - The reachability of the abstract state is the dedicated location
     [Reach], whose value is either bot or the integer 1.  A node that is not
     reached outputs the bottom memory.
   - The global dump: D(g, r) for the return-to node [r] of a call [c] is
     written only by [c], so it is the dedicated location [Dump c], set at [c]
     to the return locations (the lvalue's location evaluated at the call)
     and the callees, and read at [r]; flowing from [c] to [r], and joined
     over the activations that reach [r], it is the global dump at [r].
   - Calls: the call node binds the formals of its callees, joined over them
     (weakly when there are several), and the return-to node assigns [ret_g]
     of every callee [g] to the return locations.  A library function has a
     synthetic body (IrCfg.library) of ordinary commands and [lv := any],
     which stores any integer.
   - An allocation may fail: its value is also null.
   - The call and return edges are those of the pre-analysis's call graph (a
     sound static call graph, which the document allows), not enabled by
     the dump: the return-to node takes its reachability from the exits of
     these callees, and is reached only if the call has callees.

   Where the IR or the implementation differs from the document:
   - A string literal is a CIL constant: each one, at each node, is a global
     array (a root of its own) that the initial memory initializes.
   - The initial memory of the globals: the start node zero-initializes every
     global defined by the program (and gives any integer to the scalar parts
     of the globals it only declares) and initializes the string literals;
     the global procedure's commands then run the initializers.
   - Variadic functions bind the formals they have; unions are treated as
     structures.

   The pre-analysis runs the same transfer with weak updates, and with
   widening, to a flow-insensitive fixpoint: its memory is the premem of the
   access analysis, and the procedures of the callee expression of a call
   node in it are the call edges (and, by the call graph, decide which
   procedures are recursive, for strong updates).

   Frame locals: a local of a procedure whose address no command takes
   ([IrProgram.is_addr_taken]), other than a formal, is accessed only by the
   activation that owns it.  In a recursive procedure, such a local leaves
   every call edge (SparseAnalysis.frame_locals_of), so the abstract value at
   a point of the procedure describes only the activation executing there,
   and an update of it is strong.  A formal stays on the call edge, which
   binds it, and its updates in a recursive procedure stay weak. *)

open Sparrow_cil
open BasicDom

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

  (* a field is named by its structure and its name *)
  type t = Root of root | Field of t * string * string | Elem of t

  let compare = compare

  let rec root = function Root r -> r | Field (l, _, _) | Elem l -> root l

  (* the number of slots *)
  let rec slots = function
    | Root (Site _) -> 1
    | Root _ -> 0
    | Field (l, _, _) -> slots l
    | Elem l -> slots l + 1

  let string_of_root = function
    | GVar x -> x
    | LVar (p, x) -> p ^ ":" ^ x
    | Ret p -> p ^ ":@ret"
    | Site n -> "@" ^ Node.to_string n
    | Lit (n, str) -> Printf.sprintf "%S@%s" str (Node.to_string n)
    | Reach -> "@reach"
    | Dump n -> "@dump" ^ Node.to_string n

  let rec to_string = function
    | Root r -> string_of_root r
    | Field (l, _, f) -> to_string l ^ "." ^ f
    | Elem l -> to_string l ^ "[*]"

  let pp fmt l = Format.pp_print_string fmt (to_string l)
  let reach = Root Reach
  let dump c = Root (Dump c)
  let ret p = Root (Ret p)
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
  let field comp fld = map_keys (fun l -> Loc.Field (l, comp, fld))

  (* L[0], or L[z] for an indexing lvalue *)
  let index z p =
    LocMap.fold
      (fun l s acc ->
        match tuple (s @ [ z ]) with
        | Some s -> LocMap.add (Loc.Elem l) s acc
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
        match l with
        | Loc.Elem _ -> (
            let t, last = split_last s in
            match tuple (t @ [ Itv.plus last z ]) with
            | Some s -> LocMap.add l s acc
            | None -> acc)
        | _ -> acc)
      p bot

  (* L1 -pp L2 *)
  let diff p1 p2 =
    LocMap.fold
      (fun l s acc ->
        match (l, LocMap.find_opt l p2) with
        | Loc.Elem _, Some s' ->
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

(* ********************** *
 * Types                  *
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

(* Smashed scalar paths *)
type step = F of string * string | E

let rec extend l = function
  | [] -> l
  | F (c, f) :: p -> extend (Loc.Field (l, c, f)) p
  | E :: p -> extend (Loc.Elem l) p

let sp_memo : (int, step list list) Hashtbl.t = Hashtbl.create 64

let rec sp typ =
  match unrollType typ with
  | TComp (ci, _) -> (
      match Hashtbl.find_opt sp_memo ci.ckey with
      | Some paths -> paths
      | None ->
          let paths =
            List.concat_map
              (fun fi ->
                let c, f = Cis.canon ci fi.fname in
                List.map (fun p -> F (c, f) :: p) (sp fi.ftype))
              ci.cfields
          in
          Hashtbl.add sp_memo ci.ckey paths;
          paths)
  | TArray (t, _, _) -> List.map (fun p -> E :: p) (sp t)
  | TVoid _ | TFun _ -> []
  | _ -> [ [] ]

let is_scalar typ =
  match unrollType typ with
  | TComp _ | TArray _ | TVoid _ | TFun _ -> false
  | _ -> true

let is_object typ =
  match unrollType typ with TVoid _ | TFun _ -> false | _ -> true

let is_fun t = match unrollType t with TFun _ -> true | _ -> false

let rtype program g =
  match (IrProgram.fundecof program g).svar.vtype with
  | TFun (t, _, _, _) -> t
  | _ -> voidType

let is_variadic program g =
  match unrollType (IrProgram.fundecof program g).svar.vtype with
  | TFun (_, _, va, _) -> va
  | _ -> false

(* The string literals of the commands, with their nodes *)
let literals program =
  let found = ref [] in
  let visitor node =
    object
      inherit nopCilVisitor

      method! vexpr e =
        match e with
        | Const (CStr (str, _)) ->
            found := (node, str) :: !found;
            SkipChildren
        | _ -> DoChildren
    end
  in
  List.iter
    (fun n -> IrCfg.Cmd.visit (visitor n) (IrProgram.cmdof program n))
    (IrProgram.nodesof program);
  List.sort_uniq compare !found

(* the comparison of the intervals for a CIL comparison *)
let itv_cmp = function
  | Lt -> Itv.Lt
  | Gt -> Itv.Gt
  | Le -> Itv.Le
  | Ge -> Itv.Ge
  | Eq -> Itv.Eq
  | Ne -> Itv.Ne
  | _ -> invalid_arg "itv_cmp"

(* whether the local [x] of [p] is a frame local: no command takes its
   address, and it is not a formal *)
let is_frame_local program p x =
  (not (IrProgram.is_addr_taken p x program))
  && not (IrProgram.is_formal p x program)

let int_of_exp e =
  match getInteger (constFold true e) with
  | Some n -> ( try Some (Cilint.to_int n) with _ -> None)
  | None -> None

(* ********************** *
 * Abstract semantics     *
 * ********************** *)

module Sem = struct
  type program = IrProgram.t

  module Dom = Dom
  module Spec = Spec

  type ctx = {
    mode : AbsSem.update_mode;
    global : IrProgram.t;
    pid : InterCfg.pid;
    node : Node.t;
  }

  let ctx mode global node = { mode; global; pid = Node.get_pid node; node }
  let weak ctx = { ctx with mode = AbsSem.Weak }

  let var ctx vi =
    if vi.vglob then Loc.Root (Loc.GVar vi.vname)
    else Loc.Root (Loc.LVar (ctx.pid, vi.vname))

  let defined global g = not (IrProgram.is_undef g global)

  (* -------- expressions -------- *)

  let find = Dom.find

  let load ctx ptr typ mem =
    match unrollType typ with
    | TComp (ci, _) -> Val.of_str ci.cname ptr
    | TArray _ -> Val.of_ptr (Ptr.decay ptr)
    | TVoid _ | TFun _ -> Val.bot
    | _ -> Ptr.fold_keys (fun l v -> Val.join (find l mem) v) ptr Val.bot

  let ints f a b = Val.of_int (f a.Val.int b.Val.int)

  (* 0 or 1 when an operand may be a pointer *)
  let bool_if_ptr vs =
    if List.exists Val.may_ptr vs then Itv.of_ints 0 1 else Itv.bot

  let rec eval ctx e mem =
    match e with
    | Const (CInt (n, _, _)) ->
        Val.of_int (try Itv.of_int (Cilint.to_int n) with _ -> Itv.top)
    | Const (CChr c) -> Val.of_int (Itv.of_int (Char.code c))
    | Const (CEnum (e, _, _)) -> eval ctx e mem
    | Const (CStr (str, _)) ->
        (* the literal's array decays to a pointer to its first element *)
        Val.of_ptr (Ptr.decay (Ptr.var (Loc.Root (Loc.Lit (ctx.node, str)))))
    | Const _ -> Val.of_int Itv.top
    | Lval ((host, NoOffset) as lv) when is_fun (typeOfLval lv) -> (
        (* a function designator *)
        match host with
        | Var f -> Val.of_fn (PowProc.singleton f.vname)
        | Mem e -> eval ctx e mem)
    | Lval lv -> load ctx (eval_lv ctx lv mem) (typeOfLval lv) mem
    | AddrOf ((Var f, NoOffset) as lv) when is_fun (typeOfLval lv) ->
        Val.of_fn (PowProc.singleton f.vname)
    | AddrOf lv -> Val.of_ptr (eval_lv ctx lv mem)
    | StartOf lv -> Val.of_ptr (Ptr.decay (eval_lv ctx lv mem))
    | SizeOf _ | SizeOfE _ | SizeOfStr _ | AlignOf _ | AlignOfE _ ->
        Val.of_int
          (match int_of_exp e with Some n -> Itv.of_int n | None -> Itv.top)
    | UnOp (op, e, _) -> (
        let v = eval ctx e mem in
        match op with
        | Neg -> Val.of_int (Itv.minus Itv.zero v.int)
        | BNot -> Val.of_int (Itv.unknown_unary v.int)
        | LNot -> Val.of_int (Itv.join (Itv.l_not v.int) (bool_if_ptr [ v ])))
    | BinOp (op, a, b, _) -> eval_bop op (eval ctx a mem) (eval ctx b mem)
    | CastE (_, _, e) -> eval ctx e mem
    | Question (_, a, b, _) -> Val.join (eval ctx a mem) (eval ctx b mem)
    | AddrOfLabel _ -> Val.bot
    | Real _ | Imag _ -> Val.of_int Itv.top

  and eval_bop op a b =
    match op with
    | PlusA -> ints Itv.plus a b
    | MinusA -> ints Itv.minus a b
    | Mult -> ints Itv.times a b
    | Div -> ints Itv.divide a b
    | Shiftlt -> ints Itv.l_shift a b
    | Mod | Shiftrt | BAnd | BXor | BOr -> ints Itv.unknown_binary a b
    | Lt | Gt | Le | Ge | Eq | Ne | LAnd | LOr ->
        let f =
          match op with
          | Lt -> Itv.lt_itv
          | Gt -> Itv.gt_itv
          | Le -> Itv.le_itv
          | Ge -> Itv.ge_itv
          | Eq -> Itv.eq_itv
          | Ne -> Itv.ne_itv
          | LAnd -> Itv.l_and
          | _ -> Itv.l_or
        in
        Val.of_int (Itv.join (f a.int b.int) (bool_if_ptr [ a; b ]))
    | PlusPI | IndexPI -> Val.of_ptr (Ptr.shift a.ptr b.int)
    | MinusPI -> Val.of_ptr (Ptr.shift a.ptr (Itv.minus Itv.zero b.int))
    | MinusPP -> Val.of_int (Ptr.diff a.ptr b.ptr)

  and eval_lv ctx (host, off) mem =
    let base =
      match host with
      | Var vi -> Ptr.var (var ctx vi)
      | Mem e -> (eval ctx e mem).ptr
    in
    eval_offset ctx base off mem

  and eval_offset ctx p off mem =
    match off with
    | NoOffset -> p
    | Field (fi, off) ->
        let c, f = Cis.canon fi.fcomp fi.fname in
        eval_offset ctx (Ptr.field c f p) off mem
    | Index (e, off) ->
        eval_offset ctx (Ptr.index (eval ctx e mem).int p) off mem

  (* -------- update -------- *)

  let is_strong ctx ptr =
    match Ptr.single ptr with
    | Some (l, []) -> (
        match Loc.root l with
        | Loc.GVar _ | Loc.Ret _ | Loc.Reach | Loc.Dump _ -> true
        | Loc.LVar (p, x) ->
            (not (IrProgram.is_rec p ctx.global))
            || is_frame_local ctx.global p x
        | Loc.Site _ | Loc.Lit _ -> false)
    | _ -> false

  (* The updates of storing a value of type [typ] to [ptr]: [src path] is
     the value of the scalar part at the path, read before any update. *)
  let updates ctx ptr typ src =
    let strong = ctx.mode = AbsSem.Strong && is_strong ctx ptr in
    let paths = sp typ in
    Ptr.fold_keys
      (fun l acc ->
        List.fold_left
          (fun acc p -> (extend l p, strong && not (List.mem E p), src p) :: acc)
          acc paths)
      ptr []

  let apply ups mem =
    List.fold_left
      (fun mem (l, strong, v) ->
        if strong then Dom.add l v mem else Dom.weak_add l v mem)
      mem (List.rev ups)

  (* the source of a stored value: itself, or the fields of a struct value *)
  let source ctx typ v mem =
    match unrollType typ with
    | TComp (ci, _) ->
        let p = Val.str_of ci.cname v in
        let tbl = Hashtbl.create 8 in
        fun path ->
          (match Hashtbl.find_opt tbl path with
          | Some v -> v
          | None ->
              let v =
                Ptr.fold_keys
                  (fun l acc -> Val.join (find (extend l path) mem) acc)
                  p Val.bot
              in
              Hashtbl.add tbl path v;
              v)
    | _ -> fun _ -> v

  let store ctx ptr typ v mem =
    let src = source ctx typ v mem in
    apply (updates ctx ptr typ src) mem

  let update ctx l v mem =
    if ctx.mode = AbsSem.Strong then Dom.add l v mem else Dom.weak_add l v mem

  let fail ctx mem = if ctx.mode = AbsSem.Strong then Dom.bot else mem
  let set_reach ctx mem = update ctx Loc.reach Val.one mem
  let reachable mem = Val.reachable (Dom.find Loc.reach mem)

  (* -------- commands -------- *)

  let assume ctx e mem =
    let v = eval ctx e mem in
    let may_true =
      Val.may_ptr v || not (Itv.is_bot (Itv.prune Itv.Ne v.int Itv.zero))
    in
    if not may_true then fail ctx mem
    else
      let mem = set_reach ctx mem in
      let negate = function
        | Lt -> Ge
        | Ge -> Lt
        | Gt -> Le
        | Le -> Gt
        | Eq -> Ne
        | Ne -> Eq
        | op -> op
      in
      let target =
        match e with
        | BinOp (((Lt | Gt | Le | Ge | Eq | Ne) as op), Lval lv, e', _) ->
            Some (op, lv, e')
        | UnOp (LNot, BinOp (((Lt | Gt | Le | Ge | Eq | Ne) as op), Lval lv, e', _), _)
          ->
            Some (negate op, lv, e')
        | _ -> None
      in
      match target with
      | Some (op, lv, e') -> (
          match unrollType (typeOfLval lv) with
          | TInt _ | TEnum _ -> (
              let p = eval_lv ctx lv mem in
              match Ptr.single p with
              | Some (l, []) when is_strong ctx p ->
                  let w = find l mem in
                  let z = Itv.prune (itv_cmp op) w.int (eval ctx e' mem).int in
                  update ctx l { w with int = z } mem
              | _ -> mem)
          | _ -> mem)
      | None -> mem

  (* The call node: the bindings of the formals of every callee, joined
     over the callees (weakly when there are several), and the dump *)
  let call ctx (lvo, f, args) mem =
    let callees = PowProc.filter (defined ctx.global) (eval ctx f mem).fn in
    let lptr =
      match lvo with Some lv -> eval_lv ctx lv mem | None -> Ptr.bot
    in
    let vs = List.map (fun e -> eval ctx e mem) args in
    let bind = if PowProc.cardinal callees > 1 then weak ctx else ctx in
    let binds =
      PowProc.fold
        (fun g acc ->
          let formals = IrProgram.argsof ctx.global g in
          let nf = List.length formals and na = List.length vs in
          if nf = na || (is_variadic ctx.global g && na > nf) then
            List.concat
              (List.mapi
                 (fun i x ->
                   let v = List.nth vs i in
                   updates bind
                     (Ptr.var (Loc.Root (Loc.LVar (g, x.vname))))
                     x.vtype (source ctx x.vtype v mem))
                 formals)
            @ acc
          else acc)
        callees []
    in
    apply binds mem
    |> update ctx (Loc.dump ctx.node) { (Val.of_ptr lptr) with fn = callees }

  (* The return-to node of the call [c]: the return value of every callee
     [g], to the return locations.  It is reached if the call has callees and
     one of their exits is reached. *)
  let return ctx mem =
    let c = IrProgram.callof ctx.node ctx.global in
    let d = find (Loc.dump c) mem in
    (* the reachability that arrives from the exits, not a use of this node *)
    let returned = Val.reachable (Raw.find Loc.reach mem) in
    if PowProc.is_empty d.fn || not returned then fail ctx mem
    else
      let mem = set_reach ctx mem in
      match IrProgram.cmdof ctx.global c with
      | IrCfg.Cmd.Ccall (Some lv, _, _, _) ->
          let lptr = d.ptr in
          let sources =
            PowProc.fold
              (fun g acc ->
                let t = rtype ctx.global g in
                if is_object t then
                  let v = load ctx (Ptr.var (Loc.ret g)) t mem in
                  (t, source ctx t v mem) :: acc
                else acc)
              d.fn []
          in
          let ups =
            match sources with
            | [] -> []
            | [ (t, src) ] -> updates ctx lptr t src
            | (t, _) :: _ when List.for_all (fun (t, _) -> is_scalar t) sources
              ->
                updates ctx lptr t (fun p ->
                    List.fold_left
                      (fun v (_, src) -> Val.join v (src p))
                      Val.bot sources)
            | _ ->
                List.concat_map
                  (fun (t, src) -> updates (weak ctx) lptr t src)
                  sources
          in
          apply ups mem
      | _ -> mem

  (* -------- the initial memory -------- *)

  let start ctx mem =
    let defined_vars = Hashtbl.create 257 in
    List.iter
      (function
        | GVar (vi, _, _) -> Hashtbl.replace defined_vars vi.vname () | _ -> ())
      ctx.global.IrProgram.file.globals;
    let seen = Hashtbl.create 257 in
    let ups =
      List.fold_left
        (fun acc g ->
          match g with
          | GVar (vi, _, _) | GVarDecl (vi, _)
            when (not (is_fun vi.vtype)) && not (Hashtbl.mem seen vi.vname) ->
              Hashtbl.add seen vi.vname ();
              let v =
                if Hashtbl.mem defined_vars vi.vname then Val.of_int Itv.zero
                else Val.of_int Itv.top
              in
              updates ctx (Ptr.var (var ctx vi)) vi.vtype (fun _ -> v) @ acc
          | _ -> acc)
        [] ctx.global.IrProgram.file.globals
    in
    (* the string literals: their characters and the terminating 0 *)
    let mem =
      List.fold_left
        (fun mem (n, str) ->
          let chars =
            String.fold_left
              (fun i c -> Itv.join i (Itv.of_int (Char.code c)))
              Itv.zero str
          in
          Dom.weak_add
            (Loc.Elem (Loc.Root (Loc.Lit (n, str))))
            (Val.of_int chars) mem)
        (apply ups mem) (literals ctx.global)
    in
    set_reach ctx mem

  (* -------- nodes -------- *)

  (* whether the transfer of a node consults the reachability: the nodes
     that define nothing but what flows through them do not *)
  let checks_reach program node =
    let cfgnode = Node.get_cfgnode node in
    match IrProgram.cmdof program node with
    | IrCfg.Cmd.Cskip -> IrCfg.is_entry cfgnode || IrCfg.is_exit cfgnode
    | IrCfg.Cmd.Creturn (None, _) | IrCfg.Cmd.Casm _ -> false
    | _ -> true

  let transfer ctx mem =
    match IrProgram.cmdof ctx.global ctx.node with
    | IrCfg.Cmd.Cset (lv, e, _) ->
        store ctx (eval_lv ctx lv mem) (typeOfLval lv) (eval ctx e mem) mem
    | IrCfg.Cmd.Calloc (lv, count, _, _) ->
        let m = Itv.prune Itv.Ge (eval ctx count mem).int Itv.one in
        let p =
          Ptr.singleton (Loc.Elem (Loc.Root (Loc.Site ctx.node))) [ m; Itv.zero ]
        in
        (* or null, if it fails *)
        let v = { (Val.of_ptr p) with int = Itv.zero } in
        store ctx (eval_lv ctx lv mem) (typeOfLval lv) v mem
    | IrCfg.Cmd.Cassume (e, _) -> assume ctx e mem
    | IrCfg.Cmd.Ccall (lvo, f, args, _) -> call ctx (lvo, f, args) mem
    | IrCfg.Cmd.Creturn (Some e, _) ->
        let t = rtype ctx.global ctx.pid in
        store ctx (Ptr.var (Loc.ret ctx.pid)) t (eval ctx e mem) mem
    | IrCfg.Cmd.Cany (lv, _) ->
        store ctx (eval_lv ctx lv mem) intType (Val.of_int Itv.top) mem
    | IrCfg.Cmd.Cskip when IrCfg.is_exit (Node.get_cfgnode ctx.node) ->
        set_reach ctx mem
    | _ -> mem

  let run mode _spec node (mem, global) =
    let ctx = ctx mode global node in
    let mem =
      if Node.equal node IrProgram.start_node then start ctx mem
      else if IrProgram.is_returnnode node global then return ctx mem
      else if not (checks_reach global node) then mem
      else if not (reachable mem) then fail ctx mem
      else transfer ctx mem
    in
    (mem, global)

  let initial _ = Dom.bot
end

module Analysis = SparseAnalysis.Make (IrSkeleton) (Sem)

let () =
  Analysis.variable_of :=
    fun l ->
      match Loc.root l with
      | Loc.LVar (p, x) -> Some (p, x)
      | Loc.Ret p -> Some (p, "__return__")
      | _ -> None

(* the frame locals of the recursive procedures *)
let () =
  Analysis.frame_locals_of :=
    fun program ~defs_at:_ ~proc_local ->
      List.fold_left
        (fun acc pid ->
          if not (IrProgram.is_rec pid program) then acc
          else
            Dom.PowA.filter
              (fun l ->
                match Loc.root l with
                | Loc.LVar (p, x) -> p = pid && is_frame_local program p x
                | _ -> false)
              (proc_local pid)
            |> Dom.PowA.union acc)
        Dom.PowA.empty (IrProgram.pidsof program)

(* ************* *
 * Pre-analysis  *
 * ************* *)

let rec fixpoint nodes k (mem, global) =
  let mem' =
    List.fold_left
      (fun mem node -> fst (Sem.run AbsSem.Weak Spec.empty node (mem, global)))
      mem nodes
  in
  if Raw.le mem' mem then (k, mem)
  else fixpoint nodes (k + 1) (Raw.widen mem mem', global)

let callees_at program mem node =
  match IrProgram.cmdof program node with
  | IrCfg.Cmd.Ccall (_, f, _, _) ->
      let ctx = Sem.ctx AbsSem.Weak program node in
      PowProc.filter (Sem.defined program) (Sem.eval ctx f mem).fn
  | _ -> PowProc.empty

let pre_analysis (program : IrProgram.t) =
  let nodes = IrProgram.nodesof program in
  let k, mem = fixpoint nodes 1 (Dom.bot, program) in
  Vocab.my_prerr_endline
    ("pre-analysis: " ^ string_of_int k ^ " rounds, "
    ^ string_of_int (Dom.cardinal mem)
    ^ " bound locations");
  let program =
    List.fold_left
      (fun program node ->
        if IrProgram.is_callnode node program then
          PowProc.fold
            (fun callee program ->
              let program = IrProgram.add_call_edge node callee program in
              {
                program with
                callgraph =
                  CallGraph.add_edge (Node.get_pid node) callee
                    program.callgraph;
              })
            (callees_at program mem node)
            program
        else program)
      program nodes
  in
  let program =
    {
      program with
      callgraph = CallGraph.compute_trans_calls program.callgraph;
    }
    |> IrProgram.remove_unreachable_functions
  in
  (program, mem)

(* ************* *
 * Main analysis *
 * ************* *)

let do_analysis (program, premem) =
  let locset = Dom.keys premem in
  let spec =
    { Spec.locset; locset_fs = Analysis.flow_sensitive locset; premem }
  in
  Analysis.perform spec program
