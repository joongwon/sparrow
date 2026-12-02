(***********************************************************************)
(*                                                                     *)
(* Copyright (c) 2007-present.                                         *)
(* Programming Research Laboratory (ROPAS), Seoul National University. *)
(* All rights reserved.                                                *)
(*                                                                     *)
(* This software is distributed under the term of the BSD license.     *)
(* See the LICENSE file for details.                                   *)
(*                                                                     *)
(***********************************************************************)
(** Semantics of interval analysis.

    Evaluation order is observable (lookups may fail and some evaluations are
    kept only for their exceptions), so keep the order of the existing code when
    editing. *)

open Sparrow_cil
open BasicDom
open ItvDom

type program = Global.t

module Dom = ItvDom.Mem
module Spec = Spec.Make (Dom)

(* ********************** *
 * Abstract memory access *
 * ********************** *)

let can_strong_update mode spec callgraph locs =
  spec.Spec.unsound_update
  ||
  match mode with
  | AbsSem.Weak -> false
  | AbsSem.Strong ->
      PowLoc.cardinal locs = 1
      &&
      let loc = PowLoc.choose locs in
      Loc.is_gvar loc
      || Loc.is_lvar loc
         && ((not (CallGraph.is_rec callgraph (Loc.get_proc loc)))
            || FrameLocal.mem loc)

let update mode spec callgraph locs v mem =
  if can_strong_update mode spec callgraph locs then
    Mem.strong_update locs v mem
  else Mem.weak_update locs v mem

(* ********************************** *
 * Semantic functions for expressions *
 * ********************************** *)

let var_of_varinfo vi pid =
  if vi.vglob then Loc.of_gvar vi.vname vi.vtype
  else Loc.of_lvar pid vi.vname vi.vtype

let eval_const = function
  | CInt (n, _, _) ->
      Val.of_itv (try Itv.of_int (Cilint.to_int n) with _ -> Itv.top)
  | CChr c -> Val.of_itv (Itv.of_int (int_of_char c))
  | CReal (f, _, _) ->
      Val.of_itv (Itv.of_ints (int_of_float (floor f)) (int_of_float (ceil f)))
  | CStr _ | CWStr _ | CEnum _ -> Val.of_itv Itv.top

(* [typ] is a thunk so that a failure computing the type (e.g. [typeOf]) is
   caught as well. *)
let size_of typ =
  Val.of_itv
    (try Itv.of_int (CilHelper.byteSizeOf (typ ())) with _ -> Itv.pos)

let eval_uop spec op v =
  if Val.eq v Val.bot then Val.bot
  else
    let i = Val.itv_of_val v in
    Val.of_itv
      (match op with
      | Neg -> Itv.minus Itv.zero i
      | LNot -> Itv.l_not i
      | BNot ->
          if spec.Spec.unsound_bitwise then Itv.bot else Itv.unknown_unary i)

let eval_bop spec op a b =
  let ints op = Val.of_itv (op (Val.itv_of_val a) (Val.itv_of_val b)) in
  let pointer op =
    Val.join
      (Val.of_pow_loc (Val.pow_loc_of_val a))
      (Val.of_array (op (Val.array_of_val a) (Val.itv_of_val b)))
  in
  match op with
  | PlusA -> ints Itv.plus
  | MinusA -> ints Itv.minus
  | Mult -> ints Itv.times
  | Div -> ints Itv.divide
  | PlusPI | IndexPI -> pointer ArrayBlk.plus_offset
  | MinusPI -> pointer ArrayBlk.minus_offset
  | MinusPP ->
      Val.of_itv
        (Itv.minus
           (ArrayBlk.offsetof (Val.array_of_val a))
           (ArrayBlk.offsetof (Val.array_of_val b)))
  | Lt -> ints Itv.lt_itv
  | Gt -> ints Itv.gt_itv
  | Le -> ints Itv.le_itv
  | Ge -> ints Itv.ge_itv
  | Eq -> ints Itv.eq_itv
  | Ne -> ints Itv.ne_itv
  | LAnd -> ints Itv.l_and
  | LOr -> ints Itv.l_or
  | Shiftlt -> if spec.Spec.unsound_bitwise then a else ints Itv.l_shift
  | Shiftrt | Mod | BAnd | BXor | BOr ->
      if spec.Spec.unsound_bitwise then a else ints Itv.unknown_binary

let rec resolve_offset spec pid v os mem =
  match os with
  | NoOffset ->
      PowLoc.join (Val.pow_loc_of_val v)
        (ArrayBlk.pow_loc_of_array (Val.array_of_val v))
  | Field (f, rest) ->
      let loaded = Mem.lookup (Val.pow_loc_of_val v) mem in
      let locs =
        PowLoc.join
          (StructBlk.append_field (Val.struct_of_val v) f)
          (PowLoc.join
             (ArrayBlk.append_field (Val.array_of_val v) f)
             (StructBlk.append_field (Val.struct_of_val loaded) f))
      in
      resolve_offset spec pid (Val.of_pow_loc locs) rest mem
  | Index (e, rest) ->
      let loaded = Mem.lookup (Val.pow_loc_of_val v) mem in
      (* The index value is unused, but its evaluation may fail. *)
      ignore (eval spec pid e mem);
      resolve_offset spec pid
        (Val.of_pow_loc (ArrayBlk.pow_loc_of_array (Val.array_of_val loaded)))
        rest mem

and eval_lv spec pid (host, offset) mem =
  let v =
    match host with
    | Var vi -> Val.of_pow_loc (PowLoc.singleton (var_of_varinfo vi pid))
    | Mem e -> eval spec pid e mem
  in
  PowLoc.remove Loc.null (resolve_offset spec pid v offset mem)

and eval spec pid e mem =
  match e with
  | Const c -> eval_const c
  | Lval lv | StartOf lv -> Mem.lookup (eval_lv spec pid lv mem) mem
  | SizeOf t -> size_of (fun () -> t)
  | SizeOfE e -> size_of (fun () -> typeOf e)
  | SizeOfStr s -> Val.of_itv (Itv.of_int (String.length s + 1))
  | AlignOf t -> Val.of_itv (Itv.of_int (alignOf_int t))
  | AlignOfE _ | Real _ | Imag _ -> Val.of_itv Itv.top
  | UnOp (op, e, _) -> eval_uop spec op (eval spec pid e mem)
  | BinOp (op, a, b, _) ->
      (* The right operand is evaluated first. *)
      let b = eval spec pid b mem in
      let a = eval spec pid a mem in
      eval_bop spec op a b
  | Question (c, a, b, _) ->
      let i = Val.itv_of_val (eval spec pid c mem) in
      if Itv.is_bot i then Val.bot
      else if Itv.eq Itv.zero i then eval spec pid b mem
      else if Itv.le Itv.zero i then
        let b = eval spec pid b mem in
        let a = eval spec pid a mem in
        Val.join a b
      else eval spec pid a mem
  | CastE (_, t, e) -> (
      let v = eval spec pid e mem in
      try Val.cast (typeOf e) t v with _ -> v)
  | AddrOf lv -> Val.of_pow_loc (eval_lv spec pid lv mem)
  | AddrOfLabel _ ->
      invalid_arg
        "itvSem.ml:eval AddrOfLabel mem. Analysis does not support label \
         values."

let eval_list spec pid exps mem = List.map (fun e -> eval spec pid e mem) exps

(* ******* *
 * Pruning *
 * ******* *)

let rec prune_simple mode spec callgraph pid cond mem =
  match cond with
  | BinOp (((Lt | Gt | Le | Ge | Eq | Ne) as op), Lval x, e, _) ->
      let locs = eval_lv spec pid x mem in
      if PowLoc.cardinal locs = 1 then
        let v = Mem.lookup locs mem in
        let rhs = Val.itv_of_val (eval spec pid e mem) in
        let i = Itv.prune op (Val.itv_of_val v) rhs in
        let p =
          let ptrs = Val.pow_loc_of_val v in
          match op with
          | Eq when isZero e -> PowLoc.singleton Loc.null
          | Ne when isZero e -> PowLoc.remove Loc.null ptrs
          | _ -> ptrs
        in
        let v' =
          Val.make
            ( i,
              p,
              Val.array_of_val v,
              Val.struct_of_val v,
              Val.pow_proc_of_val v )
        in
        update mode spec callgraph locs v' mem
      else mem
  | BinOp (((LAnd | LOr) as op), e1, e2, _) ->
      let m1 = prune_simple mode spec callgraph pid e1 mem in
      let m2 = prune_simple mode spec callgraph pid e2 mem in
      if op = LAnd then Mem.meet m1 m2 else Mem.join m1 m2
  | UnOp (LNot, Lval x, _) -> prune_lvalue mode spec callgraph pid x mem true
  | Lval x -> prune_lvalue mode spec callgraph pid x mem false
  | _ -> mem

and prune_lvalue mode spec callgraph pid x mem is_zero =
  let locs = eval_lv spec pid x mem in
  if PowLoc.cardinal locs = 1 then
    let v = Mem.lookup locs mem in
    let i = Val.itv_of_val v in
    let i =
      if is_zero then Itv.meet i Itv.zero
      else Itv.join (Itv.meet i Itv.pos) (Itv.meet i Itv.neg)
    in
    update mode spec callgraph locs (Val.modify_itv i v) mem
  else mem

let prune mode spec callgraph pid cond mem =
  match CilHelper.make_cond_simple cond with
  | None -> mem
  | Some cond -> prune_simple mode spec callgraph pid cond mem

(* ******************************* *
 * Semantic functions for commands *
 * ******************************* *)

let assign mode spec callgraph pid lv e mem =
  let v = eval spec pid e mem in
  let locs = eval_lv spec pid lv mem in
  update mode spec callgraph locs v mem

let array_alloc spec node e is_static mem =
  let size = Val.itv_of_val (eval spec (Node.get_pid node) e mem) in
  (* A fresh zero per allocation: sharing Itv.zero here changes physical
     identities even though domain equality holds. *)
  let array =
    ArrayBlk.make
      (Allocsite.allocsite_of_node node)
      (Itv.of_int 0) size (Itv.of_int 1) Itv.nat
  in
  Val.join
    (Val.of_pow_loc
       (if is_static then PowLoc.bot else PowLoc.singleton Loc.null))
    (Val.of_array array)

let struct_alloc locs comp = Val.of_struct (StructBlk.make locs comp)

let string_alloc node s =
  Val.of_array
    (ArrayBlk.make
       (Allocsite.allocsite_of_string node)
       (Itv.of_int 0)
       (Itv.of_int (String.length s + 1))
       (Itv.of_int 1)
       (Itv.of_int (String.length s)))

let array_assign mode spec callgraph node lv e is_static mem =
  let v = array_alloc spec node e is_static mem in
  let locs = eval_lv spec (Node.get_pid node) lv mem in
  update mode spec callgraph locs v mem

let struct_assign mode spec callgraph pid lv comp mem =
  let locs = eval_lv spec pid lv mem in
  update mode spec callgraph locs (struct_alloc locs comp) mem

let string_assign mode spec callgraph node lv s mem =
  let str_loc =
    PowLoc.singleton (Loc.of_allocsite (Allocsite.allocsite_of_string node))
  in
  let v = string_alloc node s in
  let locs = eval_lv spec (Node.get_pid node) lv mem in
  let mem = update mode spec callgraph locs v mem in
  update mode spec callgraph str_loc (Val.of_itv Itv.nat) mem

let function_assign mode spec callgraph pid lv target mem =
  let v = Val.of_pow_proc (PowProc.singleton target) in
  let locs = eval_lv spec pid lv mem in
  update mode spec callgraph locs v mem

let return_store spec callgraph pid expression mem =
  match expression with
  | None -> mem
  | Some e ->
      let v = eval spec pid e mem in
      let locs = PowLoc.singleton (Loc.return_var pid (typeOf e)) in
      update AbsSem.Weak spec callgraph locs v mem

let assume mode spec callgraph pid e mem =
  ignore (eval spec pid e mem);
  prune mode spec callgraph pid e mem

(* [formals] gives the formal locations of a procedure. *)
let formal_groups formals targets =
  PowProc.fold
    (fun target groups -> BatSet.add (formals target) groups)
    targets BatSet.empty

(* Bind the arguments to every group of formals of matching arity; weakly if
   there are several. *)
let bind_args mode spec callgraph groups vs mem =
  let groups =
    BatSet.filter (fun locs -> List.length locs = List.length vs) groups
  in
  let mode = if BatSet.cardinal groups > 1 then AbsSem.Weak else mode in
  BatSet.fold
    (fun locations mem ->
      Vocab.list_fold2
        (fun loc v mem ->
          update mode spec callgraph (PowLoc.singleton loc) v mem)
        locations vs mem)
    groups mem

let call_return_locs targets lv =
  PowProc.fold
    (fun target locs -> PowLoc.add (Loc.return_var target (typeOfLval lv)) locs)
    targets PowLoc.empty

(* The destination is evaluated in the memory before formals are bound. *)
let user_call mode spec callgraph formals pid lvo f arguments mem dump =
  let targets = Val.pow_proc_of_val (eval spec pid f mem) in
  if PowProc.eq targets PowProc.bot then (mem, dump)
  else
    let groups = formal_groups formals targets in
    let vs = eval_list spec pid arguments mem in
    let dump =
      match lvo with
      | None -> dump
      | Some lv ->
          let returns = call_return_locs targets lv in
          ignore (Mem.lookup returns mem);
          PowProc.fold
            (fun target dump ->
              Dump.weak_add target (eval_lv spec pid lv mem) dump)
            targets dump
    in
    (bind_args mode spec callgraph groups vs mem, dump)

let call_return spec callgraph pid lv f mem =
  let targets = Val.pow_proc_of_val (eval spec pid f mem) in
  let returns = call_return_locs targets lv in
  update AbsSem.Weak spec callgraph (eval_lv spec pid lv mem)
    (Mem.lookup returns mem) mem

(* ****************************************** *
 * Semantics of undefined library functions   *
 * ****************************************** *)

let ext_site name = Allocsite.allocsite_of_ext (Some name)
let alloc_loc site = PowLoc.singleton (Loc.of_allocsite site)

let model_alloc_one mode spec cg pid lvo f mem =
  match lvo with
  | None -> mem
  | Some lv ->
      let size =
        match f.vtype with
        | TFun (TPtr (t, _), _, _, _) -> (
            try Itv.of_int (CilHelper.byteSizeOf t) with _ -> Itv.top)
        | _ -> Itv.top
      in
      let site = ext_site (SourceName.of_varinfo f) in
      let array =
        Val.of_array (ArrayBlk.make site Itv.zero Itv.one size Itv.nat)
      in
      let locations = alloc_loc site in
      let mem = update mode spec cg (eval_lv spec pid lv mem) array mem in
      update mode spec cg locations Val.itv_top mem

let model_realloc mode spec cg node lvo expressions mem =
  match (lvo, expressions) with
  | None, _ -> mem
  | Some lv, _ :: size :: _ -> array_assign mode spec cg node lv size false mem
  | Some _, _ -> failwith "Error: arguments of realloc are not given"

let model_calloc mode spec cg node lvo expressions mem =
  match (lvo, expressions) with
  | None, _ -> mem
  | Some lv, n :: size :: _ ->
      array_assign mode spec cg node lv
        (BinOp (Mult, n, size, uintType))
        false mem
  | Some _, _ -> failwith "Error: arguments of realloc are not given"

let model_scanf mode spec cg pid expressions mem =
  match expressions with
  | [] -> mem
  | _ :: rest ->
      List.fold_left
        (fun mem -> function
          | AddrOf lv ->
              update mode spec cg (eval_lv spec pid lv mem) Val.itv_top mem
          | _ -> mem)
        mem rest

let model_strdup mode spec cg node pid lvo expressions mem =
  match (lvo, expressions) with
  | Some lv, str :: _ ->
      let site = Allocsite.allocsite_of_node node in
      let source = Val.array_of_val (eval spec pid str mem) in
      let size = ArrayBlk.sizeof source in
      let null = ArrayBlk.nullof source in
      let sources = ArrayBlk.pow_loc_of_array source in
      let array =
        ArrayBlk.make site Itv.zero (Itv.minus size Itv.zero) Itv.one null
      in
      let locations = alloc_loc site in
      let v = Val.join (Val.of_array array) (Val.of_pow_loc locations) in
      let mem = update mode spec cg (eval_lv spec pid lv mem) v mem in
      update mode spec cg locations (Mem.lookup sources mem) mem
  | _ -> mem

let model_input mode spec cg pid lvo mem =
  match lvo with
  | None -> mem
  | Some lv ->
      let site = Allocsite.allocsite_of_ext None in
      let v = Val.external_value site in
      let locations = alloc_loc site in
      let mem = update mode spec cg (eval_lv spec pid lv mem) v mem in
      update mode spec cg locations Val.itv_top mem

let model_assign mode spec cg pid lvo expressions mem =
  match (lvo, expressions) with
  | Some lv, e :: _ -> assign mode spec cg pid lv e mem
  | _ -> mem

let model_strlen mode spec cg pid lvo expressions mem =
  match (lvo, expressions) with
  | Some lv, str :: _ ->
      let v = eval spec pid str mem in
      let null = ArrayBlk.nullof (Val.array_of_val v) in
      let v = Val.of_itv (Itv.meet Itv.nat null) in
      update mode spec cg (eval_lv spec pid lv mem) v mem
  | _ -> mem

let rec model_fgets mode spec cg pid lvo expressions mem =
  match expressions with
  | Lval buf :: size :: _ | StartOf buf :: size :: _ ->
      let size = Val.itv_of_val (eval spec pid size mem) in
      let locations = eval_lv spec pid buf mem in
      let array = Val.array_of_val (Mem.lookup locations mem) in
      let elements = ArrayBlk.pow_loc_of_array array in
      let v =
        Val.of_array (ArrayBlk.set_null_pos array (Itv.join Itv.zero size))
      in
      let mem = update mode spec cg locations v mem in
      update mode spec cg elements Val.itv_top mem
  | CastE (_, _, buf) :: size :: rest ->
      model_fgets mode spec cg pid lvo (buf :: size :: rest) mem
  | _ -> mem

let rec model_sprintf mode spec cg pid lvo expressions mem =
  match expressions with
  | [ Lval buf; str ] | [ StartOf buf; str ] -> (
      let source = Val.array_of_val (eval spec pid str mem) in
      let sources = ArrayBlk.pow_loc_of_array source in
      let null = ArrayBlk.nullof source in
      let locations = eval_lv spec pid buf mem in
      let array = Val.array_of_val (Mem.lookup locations mem) in
      let elements = ArrayBlk.pow_loc_of_array array in
      let v = Val.of_array (ArrayBlk.set_null_pos array null) in
      (* Reads and the return destination use the input memory; the writes
         compose over the updated one. *)
      let original = mem in
      let mem = update mode spec cg locations v mem in
      let mem =
        update mode spec cg elements (Mem.lookup sources original) mem
      in
      match lvo with
      | None -> mem
      | Some lv ->
          update mode spec cg
            (eval_lv spec pid lv original)
            (Val.of_itv null) mem)
  | [ CastE (_, _, buf); str ] | [ buf; CastE (_, _, str) ] ->
      model_sprintf mode spec cg pid lvo [ buf; str ] mem
  | _ -> (
      match lvo with
      | None -> mem
      | Some lv ->
          update mode spec cg (eval_lv spec pid lv mem) (Val.of_itv Itv.nat) mem
      )

let sparrow_arg mode spec cg pid expressions mem =
  match expressions with
  | Lval argc :: Lval argv :: _ ->
      let argv_site = ext_site "argv" in
      let argv_value = Val.of_array (ArrayBlk.input argv_site) in
      let arg_site = ext_site "arg" in
      let arg_value = Val.of_array (ArrayBlk.input arg_site) in
      let original = mem in
      let mem =
        update mode spec cg
          (eval_lv spec pid argc original)
          (Val.of_itv Itv.pos) mem
      in
      let mem =
        update mode spec cg (eval_lv spec pid argv original) argv_value mem
      in
      let mem = update mode spec cg (alloc_loc argv_site) arg_value mem in
      update mode spec cg (alloc_loc arg_site) (Val.of_itv Itv.top) mem
  | _ -> mem

let sparrow_opt mode spec cg pid expressions mem =
  match expressions with
  | Lval optind :: Lval optarg :: _ ->
      let site = ext_site "arg" in
      let v = Val.of_array (ArrayBlk.input site) in
      let original = mem in
      let mem =
        update mode spec cg
          (eval_lv spec pid optind original)
          (Val.of_itv Itv.nat) mem
      in
      let mem = update mode spec cg (eval_lv spec pid optarg original) v mem in
      update mode spec cg (alloc_loc site) (Val.of_itv Itv.top) mem
  | _ -> mem

let model_unknown mode spec cg pid lvo f mem =
  match lvo with
  | None -> mem
  | Some lv ->
      if isArithmeticType (unrollTypeDeep (typeOfLval lv)) then
        let v =
          Val.of_itv
            (if CilHelper.is_unsigned (unrollTypeDeep (typeOfLval lv)) then
               Itv.nat
             else Itv.top)
        in
        update mode spec cg (eval_lv spec pid lv mem) v mem
      else
        let site = ext_site (SourceName.of_varinfo f) in
        let v =
          Val.of_array
            (ArrayBlk.cast_array (typeOfLval lv) (ArrayBlk.extern site))
        in
        let locations = alloc_loc site in
        let mem = update mode spec cg (eval_lv spec pid lv mem) v mem in
        update mode spec cg locations Val.itv_top mem

let model_memcpy mode spec cg pid lvo expressions mem =
  match (lvo, expressions) with
  | Some lv, dst :: src :: _ ->
      let source = eval spec pid src mem in
      let destination = eval spec pid dst mem in
      let sources = ArrayBlk.pow_loc_of_array (Val.array_of_val source) in
      let destinations =
        ArrayBlk.pow_loc_of_array (Val.array_of_val destination)
      in
      let original = mem in
      let mem =
        update mode spec cg destinations (Mem.lookup sources original) mem
      in
      update mode spec cg (eval_lv spec pid lv original) destination mem
  | _ -> mem

let model_getpwent mode spec cg node pid lvo f mem =
  match (lvo, f.vtype) with
  | Some lv, TFun ((TPtr ((TComp (comp, _) as elem), _) as ptr), _, _, _) ->
      let locations = eval_lv spec pid lv mem in
      let v =
        Val.cast ptr (typeOfLval lv)
          (array_alloc spec node (SizeOf elem) false mem)
      in
      let field = List.find (fun f -> f.fname = "pw_name") comp.cfields in
      let fields = ArrayBlk.append_field (Val.array_of_val v) field in
      let site = ext_site "getpwent.pw_name" in
      let external_value = Val.of_array (ArrayBlk.input site) in
      let elements = alloc_loc site in
      let mem = update mode spec cg locations v mem in
      let mem = update mode spec cg fields external_value mem in
      update mode spec cg elements Val.itv_top mem
  | _ -> mem

(* strcpy if not [plus], strcat if [plus] *)
let rec model_string_copy plus mode spec cg pid expressions mem =
  match expressions with
  | CastE (_, _, e) :: rest ->
      model_string_copy plus mode spec cg pid (e :: rest) mem
  | [ dst; CastE (_, _, e) ] ->
      model_string_copy plus mode spec cg pid [ dst; e ] mem
  | [ Lval dst; Lval src ]
  | [ StartOf dst; StartOf src ]
  | [ Lval dst; StartOf src ]
  | [ StartOf dst; Lval src ] ->
      let source =
        Val.array_of_val (Mem.lookup (eval_lv spec pid src mem) mem)
      in
      let destination =
        Val.array_of_val (Mem.lookup (eval_lv spec pid dst mem) mem)
      in
      let null = ArrayBlk.nullof source in
      let set_null =
        if plus then ArrayBlk.plus_null_pos else ArrayBlk.set_null_pos
      in
      let v = Val.of_array (set_null destination null) in
      update mode spec cg (eval_lv spec pid dst mem) v mem
  | _ -> mem

let rec model_strncpy mode spec cg pid expressions mem =
  match expressions with
  | CastE (_, _, e) :: rest -> model_strncpy mode spec cg pid (e :: rest) mem
  | Lval dst :: _ :: size :: _ | StartOf dst :: _ :: size :: _ ->
      let array =
        Val.array_of_val (Mem.lookup (eval_lv spec pid dst mem) mem)
      in
      let size = Val.itv_of_val (eval spec pid size mem) in
      let null = Itv.join Itv.zero (Itv.minus size Itv.one) in
      let v = Val.of_array (ArrayBlk.set_null_pos array null) in
      update mode spec cg (eval_lv spec pid dst mem) v mem
  | _ -> mem

let rec model_strchr mode spec cg pid lvo expressions mem =
  match (lvo, expressions) with
  | Some _, CastE (_, _, e) :: rest ->
      model_strchr mode spec cg pid lvo (e :: rest) mem
  | Some lv, Lval str :: _ | Some lv, StartOf str :: _ ->
      let array =
        Val.array_of_val (Mem.lookup (eval_lv spec pid str mem) mem)
      in
      let null = ArrayBlk.nullof array in
      let v = Val.of_array (ArrayBlk.plus_offset array null) in
      update mode spec cg (eval_lv spec pid lv mem) v mem
  | _ -> mem

let sparrow_array_init mode spec cg node pid expressions mem =
  match expressions with
  | arr :: (Const (CInt _) :: _ as rest) ->
      let locations =
        ArrayBlk.pow_loc_of_array (Val.array_of_val (eval spec pid arr mem))
      in
      let v =
        List.fold_left
          (fun acc e -> Val.join (eval spec pid e mem) acc)
          Val.bot rest
      in
      update mode spec cg locations v mem
  | arr :: (Const (CStr _) :: _ as rest) ->
      let locations =
        ArrayBlk.pow_loc_of_array (Val.array_of_val (eval spec pid arr mem))
      in
      let v =
        List.fold_left
          (fun acc -> function
            | Const (CStr (s, _)) -> Val.join (string_alloc node s) acc
            | _ -> acc)
          Val.bot rest
      in
      update mode spec cg locations v mem
  | [] | [ _ ] -> failwith "nth"
  | _ -> mem

(* ************************************* *
 * Library functions described by ApiSem *
 * ************************************* *)

let eval_src kind pid mem e =
  match kind with
  | ApiSem.Value -> eval Spec.empty pid e mem
  | ApiSem.Array ->
      Mem.lookup (Val.all_loc_of_val (eval Spec.empty pid e mem)) mem

(* The values of the arguments whose type [select] picks, left to right. *)
let collect_values select pid mem expressions types =
  let rec collect acc expressions types =
    match (expressions, types) with
    | [], _ | _, [] -> List.rev acc
    | e :: expressions, kind :: types -> (
        match select kind with
        | None -> collect acc expressions types
        | Some (ApiSem.Fixed, kind) ->
            let v = eval_src kind pid mem e in
            collect (v :: acc) expressions types
        | Some (ApiSem.Variable, kind) ->
            if types <> [] then
              failwith
                "itvSem.ml : API encoding error (Varg not at the last position)"
            else
              List.rev_append acc
                (List.map (eval_src kind pid mem) (e :: expressions)))
  in
  collect [] expressions types

let join_values vs = List.fold_left Val.join Val.bot vs

let va_source types =
  List.exists
    (function ApiSem.Src (ApiSem.Variable, _, _) -> true | _ -> false)
    types

let process_dst mode spec cg pid sources mem e =
  let source = join_values sources in
  let locations = Val.all_loc_of_val (eval Spec.empty pid e mem) in
  update mode spec cg locations source mem

let process_buf mode spec cg node pid mem e =
  let locations = Val.all_loc_of_val (eval Spec.empty pid e mem) in
  let v = Val.external_value (Allocsite.allocsite_of_node node) in
  update mode spec cg locations v mem

let process_struct_ptr mode spec cg node pid mem e =
  let locations = Val.all_loc_of_val (eval Spec.empty pid e mem) in
  let v = Val.external_value (Allocsite.allocsite_of_node node) in
  let external_locations = Val.all_loc_of_val v in
  let mem = update mode spec cg locations v mem in
  update mode spec cg external_locations v mem

let rec process_args mode spec cg node pid expressions types sources mem =
  let has_source = va_source types || sources <> [] in
  match (expressions, types) with
  | [], _ | _, [] -> mem
  | _, [ ApiSem.Dst (ApiSem.Variable, _) ] ->
      assert has_source;
      List.fold_left (process_dst mode spec cg pid sources) mem expressions
  | _, ApiSem.Dst (ApiSem.Variable, _) :: _ ->
      failwith "API encoding error (Varg not at the last position)"
  | e :: rest, ApiSem.Dst (ApiSem.Fixed, _) :: types ->
      assert has_source;
      let mem = process_dst mode spec cg pid sources mem e in
      process_args mode spec cg node pid rest types sources mem
  | _, [ ApiSem.Buf (ApiSem.Variable, _) ] ->
      List.fold_left (process_buf mode spec cg node pid) mem expressions
  | _, ApiSem.Buf (ApiSem.Variable, _) :: _ ->
      failwith "API encoding error (Varg not at the last position)"
  | e :: rest, ApiSem.Buf (ApiSem.Fixed, _) :: types ->
      let mem = process_buf mode spec cg node pid mem e in
      process_args mode spec cg node pid rest types sources mem
  | e :: rest, ApiSem.StructPtr :: types ->
      let mem = process_struct_ptr mode spec cg node pid mem e in
      process_args mode spec cg node pid rest types sources mem
  | _ :: rest, (ApiSem.Src _ | ApiSem.Size | ApiSem.Skip) :: types ->
      process_args mode spec cg node pid rest types sources mem

(* A fresh block whose contents are [initial]; returns the memory and a
   pointer to the block. *)
let gen_block mode spec cg node initial mem =
  let site = Allocsite.allocsite_of_node node in
  let v =
    Val.of_array
      (ArrayBlk.make site (Itv.of_int 0) Itv.top (Itv.of_int 1) Itv.nat)
  in
  let mem = update mode spec cg (alloc_loc site) initial mem in
  (mem, v)

let produce_ret mode spec cg node kind va sources destinations buffers sizes mem
    =
  let one values =
    assert (List.length values = 1);
    (mem, List.hd values)
  in
  match kind with
  | ApiSem.Const | ApiSem.TaintInput -> (mem, Val.itv_top)
  | ApiSem.SrcArg -> one sources
  | ApiSem.SizeArg -> one sizes
  | ApiSem.DstArg -> one destinations
  | ApiSem.BufArg -> one buffers
  | ApiSem.TopWithSrcTaint ->
      assert (va || sources <> []);
      (mem, Val.itv_top)
  | ApiSem.AllocConst | ApiSem.AllocBuf ->
      gen_block mode spec cg node Val.itv_top mem
  | ApiSem.AllocDst ->
      assert (va || sources <> []);
      gen_block mode spec cg node (join_values sources) mem
  | ApiSem.AllocStruct ->
      let v = Val.external_value (Allocsite.allocsite_of_node node) in
      gen_block mode spec cg node v mem

let handle_api mode spec cg node pid lvo expressions mem api =
  let types = api.ApiSem.arg_typs in
  let collect select = collect_values select pid mem expressions types in
  let sources =
    collect (function ApiSem.Src (v, k, _) -> Some (v, k) | _ -> None)
  in
  let destinations =
    collect (function ApiSem.Dst (v, _) -> Some (v, ApiSem.Value) | _ -> None)
  in
  let buffers =
    collect (function ApiSem.Buf (v, _) -> Some (v, ApiSem.Value) | _ -> None)
  in
  let sizes =
    collect (function
      | ApiSem.Size -> Some (ApiSem.Fixed, ApiSem.Value)
      | _ -> None)
  in
  let mem = process_args mode spec cg node pid expressions types sources mem in
  match lvo with
  | None -> mem
  | Some lv ->
      let mem, v =
        produce_ret mode spec cg node api.ApiSem.ret_typ (va_source types)
          sources destinations buffers sizes mem
      in
      update mode spec cg (eval_lv spec pid lv mem) v mem

let mem_alloc_libs =
  [
    "__ctype_b_loc";
    "initscr";
    "newwin";
    "localtime";
    "getpwnam";
    "__errno_location";
    "opendir";
    "readdir";
    "fopen";
    "fdopen";
    "localtime";
  ]

let scaffolded_functions mode spec cg node pid lvo f expressions mem =
  if not !Options.scaffold then model_unknown mode spec cg pid lvo f mem
  else
    match SourceName.of_varinfo f with
    | "fgets" -> model_fgets mode spec cg pid lvo expressions mem
    | "sprintf" -> model_sprintf mode spec cg pid lvo expressions mem
    | "scanf" -> model_scanf mode spec cg pid expressions mem
    | "getenv" -> model_input mode spec cg pid lvo mem
    | "strdup" -> model_strdup mode spec cg node pid lvo expressions mem
    | "gettext" -> model_assign mode spec cg pid lvo expressions mem
    | "memcpy" -> model_memcpy mode spec cg pid lvo expressions mem
    | "getpwent" -> model_getpwent mode spec cg node pid lvo f mem
    | "strcpy" -> model_string_copy false mode spec cg pid expressions mem
    | "strcat" -> model_string_copy true mode spec cg pid expressions mem
    | "strncpy" -> model_strncpy mode spec cg pid expressions mem
    | "strchr" | "strrchr" -> model_strchr mode spec cg pid lvo expressions mem
    | s when List.mem s mem_alloc_libs ->
        model_alloc_one mode spec cg pid lvo f mem
    | s when ApiSem.ApiMap.mem s ApiSem.api_map ->
        handle_api mode spec cg node pid lvo expressions mem
          (ApiSem.ApiMap.find s ApiSem.api_map)
    | _ -> model_unknown mode spec cg pid lvo f mem

let undefined_call mode spec cg node pid lvo f expressions mem location =
  let name = SourceName.of_varinfo f in
  let key = CilHelper.s_location location ^ ":" ^ name in
  if BatSet.mem key spec.Spec.unsound_lib then mem
  else (
    (* The arguments are evaluated even when unused, for their failures. *)
    ignore (eval_list spec pid expressions mem);
    match name with
    | "sparrow_arg" -> sparrow_arg mode spec cg pid expressions mem
    | "sparrow_opt" -> sparrow_opt mode spec cg pid expressions mem
    | "sparrow_print" ->
        (if !Options.verbose >= 1 then
           let vs = eval_list spec pid expressions mem in
           let description =
             Vocab.string_of_list CilHelper.s_exp expressions
             ^ " @ "
             ^ CilHelper.s_location location
           in
           prerr_endline
             ("sparrow_print (" ^ description ^ ") : "
             ^ Vocab.string_of_list Val.to_string vs));
        mem
    | "sparrow_dump" ->
        if !Options.verbose >= 1 then
          prerr_endline
            ("sparrow_dump ("
            ^ CilHelper.s_location location
            ^ ") : \n" ^ Mem.to_string mem);
        mem
    | "sparrow_assume" -> (
        match expressions with
        | e :: _ -> prune mode spec cg pid e mem
        | [] -> failwith "hd")
    | "sparrow_array_init" ->
        sparrow_array_init mode spec cg node pid expressions mem
    | "strlen" -> model_strlen mode spec cg pid lvo expressions mem
    | "realloc" -> model_realloc mode spec cg node lvo expressions mem
    | "calloc" -> model_calloc mode spec cg node lvo expressions mem
    | _ -> scaffolded_functions mode spec cg node pid lvo f expressions mem)

(* ******************************* *
 * Semantic functions for commands *
 * ******************************* *)
(* Default update option is weak update. *)
let run :
    AbsSem.update_mode ->
    Spec.t ->
    Node.t ->
    Mem.t * Global.t ->
    Mem.t * Global.t =
 fun mode spec node (mem, global) ->
  let pid = Node.get_pid node in
  match InterCfg.cmdof global.icfg node with
  | IntraCfg.Cmd.Cset (l, e, _) ->
      (assign mode spec global.callgraph pid l e mem, global)
  | IntraCfg.Cmd.Calloc (l, IntraCfg.Cmd.Array e, is_static, _) ->
      (array_assign mode spec global.callgraph node l e is_static mem, global)
  | IntraCfg.Cmd.Calloc (l, IntraCfg.Cmd.Struct s, _, _) ->
      (struct_assign mode spec global.callgraph pid l s mem, global)
  | IntraCfg.Cmd.Csalloc (l, s, _) ->
      (string_assign mode spec global.callgraph node l s mem, global)
  | IntraCfg.Cmd.Cfalloc (l, fd, _) ->
      ( function_assign mode spec global.callgraph pid l fd.svar.vname mem,
        global )
  | IntraCfg.Cmd.Cassume (e, _) ->
      (assume mode spec global.callgraph pid e mem, global)
  | IntraCfg.Cmd.Ccall
      ( lvo,
        Sparrow_cil.Lval (Sparrow_cil.Var f, Sparrow_cil.NoOffset),
        arg_exps,
        loc )
    when Global.is_undef f.vname global ->
      (* undefined library functions *)
      ( undefined_call mode spec global.callgraph node pid lvo f arg_exps mem loc,
        global )
  | IntraCfg.Cmd.Ccall (lvo, f, arg_exps, _) ->
      (* user functions *)
      let formals target =
        List.map
          (fun x -> Loc.of_lvar target x.Sparrow_cil.vname x.Sparrow_cil.vtype)
          (InterCfg.argsof global.icfg target)
      in
      let mem, dump =
        user_call mode spec global.callgraph formals pid lvo f arg_exps mem
          global.dump
      in
      (mem, { global with dump })
  | IntraCfg.Cmd.Creturn (ret_opt, _) ->
      (return_store spec global.callgraph pid ret_opt mem, global)
  | IntraCfg.Cmd.Cskip when InterCfg.is_returnnode node global.icfg ->
      let callnode = InterCfg.callof node global.icfg in
      (match InterCfg.cmdof global.icfg callnode with
        | IntraCfg.Cmd.Ccall (Some lv, f, _, _) ->
            call_return spec global.callgraph pid lv f mem
        | _ -> mem)
      |> fun mem -> (mem, global)
  | IntraCfg.Cmd.Cskip -> (mem, global)
  | IntraCfg.Cmd.Casm _ -> (mem, global) (* Not supported *)
  | _ -> invalid_arg "itvSem.ml: run_cmd"

let initial _ = Mem.bot

(* Some API models deliberately evaluate operands with the default
   Spec.empty. *)
let eval_lv ?(spec = Spec.empty) pid lv mem = eval_lv spec pid lv mem
let eval ?(spec = Spec.empty) pid e mem = eval spec pid e mem

let eval_array_alloc ?(spec = Spec.empty) node e is_static mem =
  array_alloc spec node e is_static mem

let eval_string_alloc node s _mem = string_alloc node s
