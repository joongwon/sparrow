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
open Dug
open BasicDom
open AbsDom

module type S = sig
  module DUGraph : Dug.S

  type t

  val init : DUGraph.t -> t
  val pick : t -> (BasicDom.Node.t * t) option
  val push_init : BasicDom.Node.t BatSet.t -> t -> t
  val push : BasicDom.Node.t -> BasicDom.Node.t -> t -> t
  val push_set : BasicDom.Node.t -> BasicDom.Node.t BatSet.t -> t -> t
  val is_loopheader : BasicDom.Node.t -> t -> bool
end

module Make (DUGraph : Dug.S) = struct
  module DUGraph = DUGraph

  module Workorder = struct
    module H = Hashtbl.Make (Node)

    (* A node's order, head flag, canonical rank and head order (-1: none) *)
    type entry = { order : int; head : bool; rank : int; head_order : int }
    type t = entry H.t

    let is_loopheader here info =
      match H.find_opt info here with Some e -> e.head | None -> false

    (* The canonical weak topological order (CanonOrder): nodes numbered by
       their canonical key, the graph of the def-use edges that carry a
       location, Sparrow's recursive decomposition with key-order
       enumeration and key-order head tie-break.  Edge-isolated nodes get
       trailing orders in key order. *)
    let perform g =
      let nodes =
        DUGraph.fold_node (fun n acc -> (CanonOrder.key_of n, n) :: acc) g []
        |> List.sort (fun (a, n) (b, m) ->
            let c = CanonOrder.compare_key a b in
            if c <> 0 then c else Node.compare n m)
        |> List.map snd |> Array.of_list
      in
      let count = Array.length nodes in
      let index = Hashtbl.create ((2 * count) + 1) in
      Array.iteri (fun i n -> Hashtbl.replace index n i) nodes;
      let outgoing = Array.make count [] and touched = Array.make count false in
      Profiler.start_event "Worklist.graph";
      DUGraph.iter_edges
        (fun src dst ->
          if not (DUGraph.PowLoc.is_empty (DUGraph.get_abslocs src dst g)) then begin
            let s = Hashtbl.find index src and d = Hashtbl.find index dst in
            outgoing.(s) <- d :: outgoing.(s);
            touched.(s) <- true;
            touched.(d) <- true
          end)
        g;
      let successors =
        Array.map
          (fun xs -> Array.of_list (List.sort_uniq Int.compare xs))
          outgoing
      in
      Profiler.finish_event "Worklist.graph";
      Profiler.start_event "Worklist.get_order";
      let d = CanonOrder.decompose successors touched in
      Profiler.finish_event "Worklist.get_order";
      let entries = H.create ((2 * count) + 1) in
      Array.iteri
        (fun i n ->
          H.replace entries n
            {
              order = d.CanonOrder.orders.(i);
              head = d.heads.(i);
              rank = i;
              head_order = d.head_orders.(i);
            })
        nodes;
      entries
  end

  (* order, canonical rank, node: the order number first, then the canonical
     rank (the key order).  The rank is unique per node. *)
  module Ord = struct
    type t = int * int * DUGraph.node

    let compare (o1, r1, _) (o2, r2, _) =
      let cmp_o = o1 - o2 in
      if cmp_o = 0 then Int.compare r1 r2 else cmp_o
  end

  module S = BatSet.Make (Ord)

  type t = { set : S.t; order : Workorder.t }

  (* The entry of node [n] reached along an inner edge (a successor not
     after its source) at a loop head takes the head order. *)
  let entry inner n ws =
    let e = Workorder.H.find ws.order n in
    let o =
      if inner && e.Workorder.head && e.head_order >= 0 then e.head_order
      else e.order
    in
    (o, e.rank, n)

  let queue is_inneredge n wl =
    { wl with set = S.add (entry is_inneredge n wl) wl.set }

  let compare_order succ idx ws =
    match
      (Workorder.H.find_opt ws.order idx, Workorder.H.find_opt ws.order succ)
    with
    | Some i, Some s ->
        Ord.compare (s.order, s.rank, succ) (i.order, i.rank, idx) <= 0
    | _ -> false

  let push_init nodes ws =
    BatSet.fold (fun n works -> queue false n works) nodes ws

  let push : Node.t -> Node.t -> t -> t =
   fun idx succ ws ->
    let bInnerLoop = compare_order succ idx ws in
    queue bInnerLoop succ ws

  let push_set : Node.t -> Node.t BatSet.t -> t -> t =
   fun idx succs ws ->
    BatSet.fold
      (fun succ works ->
        let bInnerLoop = compare_order succ idx works in
        queue bInnerLoop succ works)
      succs ws

  let init dug = { set = S.empty; order = Workorder.perform dug }
  let is_loopheader idx ws = Workorder.is_loopheader idx ws.order

  let pick ws =
    try
      let (_, _, n), set = S.pop_min ws.set in
      let ws = { ws with set } in
      Some (n, ws)
    with Not_found -> None
end
