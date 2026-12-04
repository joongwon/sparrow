(* Sparche (pronounced "spark"): the archetype of sparse analysis, from which
   analyzers for other languages are to be derived; here on the sparse
   analysis framework for C.  Its domain is SparcheDomain and its abstract
   semantics SparcheSem; this is the analysis: the sparse analysis of the
   semantics (Analysis), after the pre-analysis.

   The pre-analysis runs the same transfer with weak updates, and with
   widening, to a flow-insensitive fixpoint: its memory is the premem of the
   access analysis, and the procedures of the callee expression of a call
   node in it are the call edges (and, by the call graph, decide which
   procedures are recursive, for strong updates). *)

open BasicDom
open SparcheDomain
open SparcheSem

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
