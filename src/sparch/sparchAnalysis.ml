(* Sparch (pronounced "spark"): the archetype of sparse analysis, from which
   analyzers for other languages are to be derived; here on the sparse
   analysis framework for C.

   Locations are variables: globals, the locals of a procedure, the return
   slot of a procedure and allocation sites (malloc and string literals; an
   allocation site is a variable named after its node).  Fields and array
   elements are their base variable (field- and index-insensitive).  A value
   is the locations it may point to and the procedures it may be: a function
   [f] is the global variable [f] holding the procedure [f] (Cfalloc), so a
   call through a pointer reads the procedures at the pointed-to locations,
   like ItvSem.

   The pre-analysis runs the same transfer with weak updates to a
   flow-insensitive fixpoint: its memory is the premem of the access analysis,
   and the procedures of the callee expression of a call node in it are the
   call edges. *)

open Sparrow_cil
open BasicDom

module Loc = struct
  type t =
    | GVar of string
    | LVar of InterCfg.pid * string
    | Ret of InterCfg.pid
    | Alloc of string

  let compare = compare

  let to_string = function
    | GVar x -> x
    | LVar (p, x) -> p ^ ":" ^ x
    | Ret p -> p ^ ":@return"
    | Alloc n -> "alloc@" ^ n

  let pp fmt l = Format.pp_print_string fmt (to_string l)
end

module PowLoc = PowDom.MakeCPO (Loc)

module Val = struct
  type t = PowLoc.t * PowProc.t

  let compare (a1, b1) (a2, b2) =
    let c = PowLoc.compare a1 a2 in
    if c <> 0 then c else PowProc.compare b1 b2

  let bot = (PowLoc.bot, PowProc.bot)
  let le (a1, b1) (a2, b2) = PowLoc.le a1 a2 && PowProc.le b1 b2
  let eq (a1, b1) (a2, b2) = PowLoc.eq a1 a2 && PowProc.eq b1 b2
  let join (a1, b1) (a2, b2) = (PowLoc.join a1 a2, PowProc.join b1 b2)
  let meet (a1, b1) (a2, b2) = (PowLoc.meet a1 a2, PowProc.meet b1 b2)
  let widen = join
  let narrow = meet

  let to_string (a, b) =
    "(" ^ PowLoc.to_string a ^ ", " ^ PowProc.to_string b ^ ")"

  let pp fmt v = Format.pp_print_string fmt (to_string v)
  let of_locs l = (l, PowProc.bot)
  let of_procs p = (PowLoc.bot, p)
  let locs = fst
  let procs = snd
end

module Dom = InstrumentedMem.Make (MapDom.MakeCPO (Loc) (Val))
module Spec = Spec.Make (Dom)

module Sem = struct
  module Dom = Dom
  module Spec = Spec

  let var vi pid = if vi.vglob then Loc.GVar vi.vname else Loc.LVar (pid, vi.vname)
  let site node = Loc.Alloc (Node.to_string node)
  let lookup locs mem = PowLoc.fold (fun l v -> Val.join (Dom.find l mem) v) locs Val.bot

  let rec eval pid e mem =
    match e with
    | Lval lv -> lookup (eval_lv pid lv mem) mem
    | StartOf lv | AddrOf lv -> Val.of_locs (eval_lv pid lv mem)
    | UnOp (_, e, _) | CastE (_, _, e) -> eval pid e mem
    | BinOp ((Lt | Gt | Le | Ge | Eq | Ne | LAnd | LOr), _, _, _) -> Val.bot
    | BinOp (_, a, b, _) -> Val.join (eval pid a mem) (eval pid b mem)
    | Question (_, a, b, _) -> Val.join (eval pid a mem) (eval pid b mem)
    | _ -> Val.bot

  (* offsets are their base *)
  and eval_lv pid (host, _) mem =
    match host with
    | Var vi -> PowLoc.singleton (var vi pid)
    | Mem e -> Val.locs (eval pid e mem)

  let strong_updatable global = function
    | Loc.GVar _ -> true
    | Loc.LVar (p, _) -> not (Global.is_rec p global)
    | Loc.Ret _ | Loc.Alloc _ -> false

  let update mode global locs v mem =
    if
      mode = AbsSem.Strong
      && PowLoc.cardinal locs = 1
      && strong_updatable global (PowLoc.choose locs)
    then Dom.add (PowLoc.choose locs) v mem
    else PowLoc.fold (fun l mem -> Dom.weak_add l v mem) locs mem

  let defined global procs =
    PowProc.filter (fun p -> not (Global.is_undef p global)) procs

  let callees global pid f mem = defined global (Val.procs (eval pid f mem))

  let user_call mode global pid f args mem =
    let targets = callees global pid f mem in
    let vs = List.map (fun e -> eval pid e mem) args in
    let groups =
      PowProc.fold
        (fun t gs ->
          let formals =
            List.map
              (fun x -> Loc.LVar (t, x.vname))
              (InterCfg.argsof global.Global.icfg t)
          in
          if List.length formals = List.length vs then BatSet.add formals gs
          else gs)
        targets BatSet.empty
    in
    let mode = if BatSet.cardinal groups > 1 then AbsSem.Weak else mode in
    BatSet.fold
      (fun formals mem ->
        List.fold_left2
          (fun mem l v -> update mode global (PowLoc.singleton l) v mem)
          mem formals vs)
      groups mem

  let run mode _spec node (mem, global) =
    let pid = Node.get_pid node in
    let icfg = global.Global.icfg in
    let mem =
      match InterCfg.cmdof icfg node with
      | IntraCfg.Cmd.Cset (lv, e, _) ->
          update mode global (eval_lv pid lv mem) (eval pid e mem) mem
      | IntraCfg.Cmd.Calloc (lv, IntraCfg.Cmd.Array _, false, _)
      | IntraCfg.Cmd.Csalloc (lv, _, _) ->
          update mode global (eval_lv pid lv mem)
            (Val.of_locs (PowLoc.singleton (site node)))
            mem
      (* a declared array or structure is its variable *)
      | IntraCfg.Cmd.Calloc (_, _, _, _) -> mem
      | IntraCfg.Cmd.Cfalloc (lv, fd, _) ->
          update mode global (eval_lv pid lv mem)
            (Val.of_procs (PowProc.singleton fd.svar.vname))
            mem
      | IntraCfg.Cmd.Ccall (lvo, (Lval (Var f, NoOffset)), args, _)
        when Global.is_undef f.vname global -> (
          (* a library function: the result may be a block it allocates
             (realloc, calloc, strdup, ...: one allocation site per call) or
             any argument (which are read even without a result, for what
             observes them, such as sparrow_print) *)
          let v =
            List.fold_left
              (fun v e -> Val.join v (eval pid e mem))
              (Val.of_locs (PowLoc.singleton (site node)))
              args
          in
          match lvo with
          | None -> mem
          | Some lv -> update mode global (eval_lv pid lv mem) v mem)
      | IntraCfg.Cmd.Ccall (_, f, args, _) -> user_call mode global pid f args mem
      | IntraCfg.Cmd.Creturn (Some e, _) ->
          update AbsSem.Weak global (PowLoc.singleton (Loc.Ret pid)) (eval pid e mem) mem
      | IntraCfg.Cmd.Cskip when InterCfg.is_returnnode node icfg -> (
          match InterCfg.cmdof icfg (InterCfg.callof node icfg) with
          | IntraCfg.Cmd.Ccall (Some lv, f, _, _) ->
              let rets =
                PowProc.fold
                  (fun t -> PowLoc.add (Loc.Ret t))
                  (callees global pid f mem) PowLoc.empty
              in
              if PowLoc.is_empty rets then mem
              else update AbsSem.Weak global (eval_lv pid lv mem) (lookup rets mem) mem
          | _ -> mem)
      | IntraCfg.Cmd.Creturn (None, _)
      | IntraCfg.Cmd.Cassume _ | IntraCfg.Cmd.Casm _ | IntraCfg.Cmd.Cskip ->
          mem
      | _ -> invalid_arg "sparchAnalysis: run"
    in
    (mem, global)

  let initial _ = Dom.bot
end

module Analysis = SparseAnalysis.Make (Sem)

(* ************* *
 * Pre-analysis  *
 * ************* *)

let rec fixpoint nodes k (mem, global) =
  let mem' =
    List.fold_left
      (fun mem node -> fst (Sem.run AbsSem.Weak Spec.empty node (mem, global)))
      mem nodes
  in
  if Dom.le mem' mem then (k, mem) else fixpoint nodes (k + 1) (mem', global)

let callees_at global mem node =
  match InterCfg.cmdof global.Global.icfg node with
  | IntraCfg.Cmd.Ccall (_, f, _, _) ->
      Sem.callees global (Node.get_pid node) f mem
  | _ -> PowProc.empty

let pre_analysis (global : Global.t) =
  let nodes = InterCfg.nodesof global.icfg in
  let k, mem = fixpoint nodes 1 (Dom.bot, global) in
  Vocab.my_prerr_endline
    ("pre-analysis: " ^ string_of_int k ^ " rounds, "
    ^ string_of_int (Dom.cardinal mem) ^ " bound locations");
  let icfg, callgraph =
    List.fold_left
      (fun (icfg, cg) node ->
        if InterCfg.is_callnode node icfg then
          PowProc.fold
            (fun callee (icfg, cg) ->
              ( InterCfg.add_call_edge node callee icfg,
                CallGraph.add_edge (Node.get_pid node) callee cg ))
            (callees_at global mem node) (icfg, cg)
        else (icfg, cg))
      (global.icfg, global.callgraph) nodes
  in
  let global =
    { global with icfg; callgraph = CallGraph.compute_trans_calls callgraph }
    |> Global.remove_unreachable_functions
  in
  (global, mem)

(* ************* *
 * Main analysis *
 * ************* *)

let locset mem =
  Dom.foldi
    (fun l v s -> PowLoc.union (Val.locs v) (PowLoc.add l s))
    mem PowLoc.empty

let do_analysis (global, premem) =
  let locset = locset premem in
  let spec = { Spec.empty with Spec.locset; locset_fs = locset; premem } in
  Analysis.perform spec global
