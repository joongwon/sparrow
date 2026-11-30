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
open Vocab
open AbsDom
open BasicDom

module type S = sig
  module Loc : SET
  module PowLoc : PowDom.CPO with type elt = Loc.t

  module Info : sig
    type t
    type kind

    val empty : t
    val def : kind
    val use : kind
    val all : kind
    val add : kind -> Loc.t -> t -> t
    val union : t -> t -> t
    val filter_out : PowLoc.t -> t -> t
    val accessof : t -> PowLoc.t
    val useof : t -> PowLoc.t
    val defof : t -> PowLoc.t
  end

  module LocMap : BatMap.S with type key = Loc.t

  type t
  type info = Info.t

  val empty : t
  val add_node : BasicDom.Node.t -> Info.t -> t -> t
  val add_proc : BasicDom.Proc.t -> Info.t -> t -> t
  val add_proc_reach : BasicDom.Proc.t -> Info.t -> t -> t
  val add_proc_local : BasicDom.Proc.t -> Loc.t -> t -> t
  val add_proc_reach_wo_local : BasicDom.Proc.t -> Info.t -> t -> t
  val add_def_nodes : Loc.t -> BasicDom.PowNode.t -> t -> t
  val add_use_nodes : Loc.t -> BasicDom.PowNode.t -> t -> t
  val fold : (BasicDom.Node.t -> Info.t -> 'a -> 'a) -> t -> 'a -> 'a
  val fold_proc : (BasicDom.Proc.t -> Info.t -> 'a -> 'a) -> t -> 'a -> 'a

  val fold_proc_local :
    (BasicDom.Proc.t -> PowLoc.t -> 'a -> 'a) -> t -> 'a -> 'a

  val find_node : BasicDom.Node.t -> t -> Info.t
  val find_proc : Proc.t -> t -> Info.t
  val find_proc_reach : Proc.t -> t -> Info.t
  val find_proc_reach_wo_local : BasicDom.Proc.t -> t -> Info.t
  val find_proc_local : BasicDom.Proc.t -> t -> PowLoc.t
  val find_def_nodes : Loc.t -> t -> BasicDom.PowNode.t
  val find_use_nodes : Loc.t -> t -> BasicDom.PowNode.t
  val find_single_defs : t -> PowLoc.t
  val restrict_access : t -> PowLoc.t -> t
end

module Make (Dom : MapDom.CPO) = struct
  module PowLoc = Dom.PowA
  module Loc = Dom.A

  module Info = struct
    type kind = DEF | USE | ALL
    type t = { def : PowLoc.t; use : PowLoc.t }

    let def = DEF
    let use = USE
    let all = ALL
    let empty = { def = PowLoc.empty; use = PowLoc.empty }

    let add : kind -> Loc.t -> t -> t =
     fun m a info ->
      match m with
      | USE -> { info with use = PowLoc.add a info.use }
      | DEF -> { info with def = PowLoc.add a info.def }
      | ALL -> { use = PowLoc.add a info.use; def = PowLoc.add a info.def }

    let accessof : t -> PowLoc.t = fun l -> PowLoc.union l.def l.use
    let useof : t -> PowLoc.t = fun l -> l.use
    let defof : t -> PowLoc.t = fun l -> l.def

    (* Summaries grow one node or callee at a time; the steps are not hash-consed *)
    let union : t -> t -> t =
     fun l1 l2 ->
      {
        use = PowLoc.union_unshared l1.use l2.use;
        def = PowLoc.union_unshared l1.def l2.def;
      }

    let restrict : PowLoc.t -> t -> t =
     fun addrs l ->
      { use = PowLoc.inter l.use addrs; def = PowLoc.inter l.def addrs }

    let filter_out : PowLoc.t -> t -> t =
     fun addrs l ->
      { use = PowLoc.diff l.use addrs; def = PowLoc.diff l.def addrs }
  end

  module ProcMap = BatMap.Make (Proc)
  module NodeMap = BatMap.Make (Node)
  module LocMap = BatMap.Make (Loc)

  type info = Info.t

  type t = {
    access : info NodeMap.t;
    access_proc : info ProcMap.t;
    access_proc_reach : info ProcMap.t;
    access_proc_reach_wo_local : info ProcMap.t;
    access_proc_local : PowLoc.t ProcMap.t;
    def_nodes : PowNode.t LocMap.t;
    use_nodes : PowNode.t LocMap.t;
  }

  let empty =
    {
      access = NodeMap.empty;
      access_proc = ProcMap.empty;
      access_proc_reach = ProcMap.empty;
      access_proc_reach_wo_local = ProcMap.empty;
      access_proc_local = ProcMap.empty;
      def_nodes = LocMap.empty;
      use_nodes = LocMap.empty;
    }

  let find_node : Node.t -> t -> info =
   fun n t -> try NodeMap.find n t.access with _ -> Info.empty

  let find_proc : Proc.t -> t -> info =
   fun pid t -> try ProcMap.find pid t.access_proc with _ -> Info.empty

  (* abstract locations exclusively accessed in the given function *)
  let find_proc_local : Proc.t -> t -> PowLoc.t =
   fun pid t ->
    try ProcMap.find pid t.access_proc_local with _ -> PowLoc.empty

  let find_proc_reach : Proc.t -> t -> info =
   fun pid t -> try ProcMap.find pid t.access_proc_reach with _ -> Info.empty

  let find_proc_reach_wo_local : Proc.t -> t -> info =
   fun pid t ->
    try ProcMap.find pid t.access_proc_reach_wo_local with _ -> Info.empty

  let find_def_nodes : Loc.t -> t -> PowNode.t =
   fun x t -> try LocMap.find x t.def_nodes with _ -> PowNode.empty

  let find_use_nodes : Loc.t -> t -> PowNode.t =
   fun x t -> try LocMap.find x t.use_nodes with _ -> PowNode.empty

  let find_single_defs : t -> PowLoc.t =
   fun t ->
    LocMap.fold
      (fun loc nodes ->
        if PowNode.cardinal nodes = 1 then PowLoc.add loc else id)
      t.def_nodes PowLoc.empty

  let restrict_access : t -> PowLoc.t -> t =
   fun t locs ->
    {
      t with
      access =
        NodeMap.fold
          (fun node access -> NodeMap.add node (Info.restrict locs access))
          t.access NodeMap.empty;
    }

  let add_node node info access =
    { access with access = NodeMap.add node info access.access }

  let add_proc pid info access =
    {
      access with
      access_proc =
        ProcMap.modify_def Info.empty pid (Info.union info) access.access_proc;
    }

  let add_proc_reach pid info access =
    {
      access with
      access_proc_reach = ProcMap.add pid info access.access_proc_reach;
    }

  let add_proc_reach_wo_local pid info access =
    {
      access with
      access_proc_reach_wo_local =
        ProcMap.add pid info access.access_proc_reach_wo_local;
    }

  let add_proc_local pid loc access =
    {
      access with
      access_proc_local =
        ProcMap.modify_def PowLoc.empty pid (PowLoc.add loc)
          access.access_proc_local;
    }

  let add_def_nodes x nodes access =
    { access with def_nodes = LocMap.add x nodes access.def_nodes }

  let add_use_nodes x nodes access =
    { access with use_nodes = LocMap.add x nodes access.use_nodes }

  let fold f access a = NodeMap.fold f access.access a
  let fold_proc f access a = ProcMap.fold f access.access_proc a
  let fold_proc_local f access a = ProcMap.fold f access.access_proc_local a
end
