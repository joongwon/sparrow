(* The abstract semantics of Sparche is that of "A New Abstract Semantics
   for Sparrow" (sparrow-sem-v3, revision 2d59762), on the IR of Sparche
   (IrProgram):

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

   Frame locals: a local of a procedure whose address no command takes
   ([IrProgram.is_addr_taken]), other than a formal, is accessed only by the
   activation that owns it.  In a recursive procedure, such a local leaves
   every call edge (SparseAnalysis.frame_locals_of), so the abstract value at
   a point of the procedure describes only the activation executing there,
   and an update of it is strong.  A formal stays on the call edge, which
   binds it, and its updates in a recursive procedure stay weak. *)

open Sparrow_cil
open BasicDom
open SparcheDomain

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

(* ********************** *
 * Abstract semantics     *
 * ********************** *)

module Sem = struct
  type global = IrProgram.t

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
    if vi.vglob then Loc.of_root (Loc.GVar vi.vname)
    else Loc.of_root (Loc.LVar (ctx.pid, vi.vname))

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
        Val.of_ptr (Ptr.decay (Ptr.var (Loc.of_root (Loc.Lit (ctx.node, str)))))
    | Const _ -> Val.of_int Itv.top
    | Lval ((host, NoOffset) as lv) when CilHelper.is_fun (typeOfLval lv) -> (
        (* a function designator *)
        match host with
        | Var f -> Val.of_fn (PowProc.singleton f.vname)
        | Mem e -> eval ctx e mem)
    | Lval lv -> load ctx (eval_lv ctx lv mem) (typeOfLval lv) mem
    | AddrOf ((Var f, NoOffset) as lv) when CilHelper.is_fun (typeOfLval lv) ->
        Val.of_fn (PowProc.singleton f.vname)
    | AddrOf lv -> Val.of_ptr (eval_lv ctx lv mem)
    | StartOf lv -> Val.of_ptr (Ptr.decay (eval_lv ctx lv mem))
    | SizeOf _ | SizeOfE _ | SizeOfStr _ | AlignOf _ | AlignOfE _ ->
        Val.of_int
          (match CilHelper.int_of_exp e with
          | Some n -> Itv.of_int n
          | None -> Itv.top)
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
    let paths = Path.scalars typ in
    Ptr.fold_keys
      (fun l acc ->
        List.fold_left
          (fun acc p -> (Loc.extend l p, strong && not (List.mem Path.Elem p), src p) :: acc)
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
                  (fun l acc -> Val.join (find (Loc.extend l path) mem) acc)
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
          if nf = na || (IrProgram.is_variadic ctx.global g && na > nf) then
            List.concat
              (List.mapi
                 (fun i x ->
                   let v = List.nth vs i in
                   updates bind
                     (Ptr.var (Loc.of_root (Loc.LVar (g, x.vname))))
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
                let t = IrProgram.rtype ctx.global g in
                if CilHelper.is_object t then
                  let v = load ctx (Ptr.var (Loc.ret g)) t mem in
                  (t, source ctx t v mem) :: acc
                else acc)
              d.fn []
          in
          let ups =
            match sources with
            | [] -> []
            | [ (t, src) ] -> updates ctx lptr t src
            | (t, _) :: _
              when List.for_all (fun (t, _) -> CilHelper.is_scalar t) sources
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
            when (not (CilHelper.is_fun vi.vtype))
                 && not (Hashtbl.mem seen vi.vname) ->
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
            (Loc.extend (Loc.of_root (Loc.Lit (n, str))) [ Path.Elem ])
            (Val.of_int chars) mem)
        (apply ups mem) (IrProgram.literals ctx.global)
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
          Ptr.singleton
            (Loc.extend (Loc.of_root (Loc.Site ctx.node)) [ Path.Elem ])
            [ m; Itv.zero ]
        in
        (* or null, if it fails *)
        let v = { (Val.of_ptr p) with int = Itv.zero } in
        store ctx (eval_lv ctx lv mem) (typeOfLval lv) v mem
    | IrCfg.Cmd.Cassume (e, _) -> assume ctx e mem
    | IrCfg.Cmd.Ccall (lvo, f, args, _) -> call ctx (lvo, f, args) mem
    | IrCfg.Cmd.Creturn (Some e, _) ->
        let t = IrProgram.rtype ctx.global ctx.pid in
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
