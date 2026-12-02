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
(* Access Pre-Analysis Framework *)
open Vocab
open BasicDom
open AbsSem
open Access

module type GENERIC = sig
  type program

  module Dom : InstrumentedMem.S
  module Loc : AbsDom.SET
  module PowLoc : PowDom.CPO
  module Access : Access.S with type Loc.t = Loc.t and type PowLoc.t = PowLoc.t

  val perform :
    program ->
    Access.PowLoc.t ->
    (BasicDom.Node.t -> Dom.t * program -> Dom.t * program) ->
    Dom.t ->
    Access.t
end

module type S = GENERIC with type program := Global.t

module MakeGeneric
    (P : Skeleton.S)
    (Sem : AccessSem.GENERIC with type program = P.t) =
struct
  type program = P.t

  module Access = Sem.Dom.Access
  module Loc = Sem.Dom.A
  module PowLoc = Sem.Dom.PowA
  module Dom = Sem.Dom
  module LocMap = Access.LocMap

  let init_access :
      program ->
      PowLoc.t ->
      Dom.t ->
      (Node.t -> Dom.t * program -> Dom.t * program) ->
      Access.t =
   fun global locset mem f ->
    let nodes = P.nodes global in
    list_fold
      (fun node ->
        Access.add_node node (Sem.accessof ~locset global node f mem))
      nodes Access.empty

  let init_access_proc : Access.t -> Access.t =
   fun access ->
    let add_access_node node access m =
      Access.add_proc (Node.get_pid node) access m
    in
    Access.fold add_access_node access access

  let init_access_proc_reach :
      InterCfg.pid list -> program -> Access.t -> Access.t =
   fun pids global access ->
    list_fold
      (fun pid ->
        let trans = P.trans_callees pid global in
        let info =
          Access.Info.empty
          |> PowProc.fold
               (fun callee ->
                 Access.Info.union (Access.find_proc callee access))
               trans
          |> Access.Info.union (Access.find_proc pid access)
        in
        Access.add_proc_reach pid info)
      pids access

  let init_access_proc_reach_wo_local :
      InterCfg.pid list -> program -> Access.t -> Access.t =
   fun pids global access ->
    list_fold
      (fun pid ->
        let trans = P.trans_callees pid global |> PowProc.add pid in
        Access.find_proc_reach pid access
        |> PowProc.fold
             (fun callee ->
               let local = Access.find_proc_local callee access in
               Access.Info.filter_out local)
             trans
        |> Access.add_proc_reach_wo_local pid)
      pids access

  let init_access_proc_local : Access.t -> Access.t =
   fun access ->
    let update_loc2proc_1 pid loc (loc2proc, nonlocals) =
      if LocMap.mem loc loc2proc then
        let loc2proc = LocMap.remove loc loc2proc in
        let nonlocals = PowLoc.add loc nonlocals in
        (loc2proc, nonlocals)
      else
        let loc2proc = LocMap.add loc pid loc2proc in
        (loc2proc, nonlocals)
    in
    let update_loc2proc pid acc_of_pid (loc2proc, nonlocals) =
      let locs = PowLoc.diff (Access.Info.accessof acc_of_pid) nonlocals in
      PowLoc.fold (update_loc2proc_1 pid) locs (loc2proc, nonlocals)
    in
    let loc2proc, _ =
      Access.fold_proc update_loc2proc access (LocMap.empty, PowLoc.empty)
    in
    let add_loc_pid loc pid = Access.add_proc_local pid loc in
    LocMap.fold add_loc_pid loc2proc access

  let init_defs_of : Access.t -> Access.t =
   fun access ->
    Access.fold
      (fun node info access ->
        PowLoc.fold
          (fun loc access ->
            let old_nodes = Access.find_def_nodes loc access in
            Access.add_def_nodes loc (PowNode.add node old_nodes) access)
          (Access.Info.defof info) access)
      access access

  let init_uses_of : Access.t -> Access.t =
   fun access ->
    Access.fold
      (fun node info access ->
        PowLoc.fold
          (fun loc access ->
            let old_nodes = Access.find_use_nodes loc access in
            Access.add_use_nodes loc (PowNode.add node old_nodes) access)
          (Access.Info.useof info) access)
      access access

  let perform :
      program ->
      Access.PowLoc.t ->
      (Node.t -> Dom.t * program -> Dom.t * program) ->
      Dom.t ->
      Access.t =
   fun global locset sem mem ->
    let pids = P.pids global in
    init_access global locset mem sem
    |> init_access_proc
    |> init_access_proc_reach pids global
    |> init_access_proc_local
    |> init_access_proc_reach_wo_local pids global
    |> init_defs_of |> init_uses_of
end

module Make (Sem : AccessSem.S) =
  MakeGeneric
    (SparrowSkeleton)
    (struct
      type program = Global.t

      include Sem
    end)
