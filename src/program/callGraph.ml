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
open BasicDom
open Yojson.Safe
open InterCfg

module G = struct
  include Graph.Imperative.Digraph.Concrete (BasicDom.Proc)

  let succ g pid = try succ g pid with _ -> []
end

type t = { graph : G.t; trans_calls : G.t }

let create () = { graph = G.create (); trans_calls = G.create () }

let add_edge : BasicDom.Proc.t -> BasicDom.Proc.t -> t -> t =
 fun src dst g ->
  G.add_edge g.graph src dst;
  g

let callees : BasicDom.Proc.t -> t -> PowProc.t =
 fun pid g -> G.succ g.graph pid |> PowProc.of_list

let trans_callees : BasicDom.Proc.t -> t -> PowProc.t =
 fun pid g -> G.succ g.trans_calls pid |> PowProc.of_list

module Scc = Graph.Components.Make (G)

(* The transitive closure (paths of length >= 1) by the strongly connected
   components: the components are numbered so that an arc goes to a component
   of no greater number, so a component's reach is complete before any
   component that calls into it. The reach of a component is the targets of
   its arcs and the reach of the components they lead to; every member of a
   component has the component's reach (a member of a cyclic component is the
   target of an arc inside it). *)
let closure graph =
  let n, comp = Scc.scc graph in
  let members = Array.make n [] in
  G.iter_vertex (fun v -> members.(comp v) <- v :: members.(comp v)) graph;
  let reach = Array.make n PowProc.empty in
  for c = 0 to n - 1 do
    reach.(c) <-
      List.fold_left
        (fun acc u ->
          List.fold_left
            (fun acc w ->
              let acc = PowProc.add w acc in
              if comp w = c then acc else PowProc.union reach.(comp w) acc)
            acc (G.succ graph u))
        PowProc.empty members.(c)
  done;
  let trans = G.create ~size:(G.nb_vertex graph) () in
  G.iter_vertex
    (fun u ->
      G.add_vertex trans u;
      PowProc.iter (fun w -> G.add_edge trans u w) reach.(comp u))
    graph;
  trans

let compute_trans_calls : t -> t =
 fun callgraph -> { callgraph with trans_calls = closure callgraph.graph }

let is_rec : t -> InterCfg.pid -> bool =
 fun callgraph pid ->
  try
    let trans = G.succ callgraph.trans_calls pid in
    List.mem pid trans
  with _ -> true
(* conservative answer for exceptional cases (e.g., unreachable functions) *)

let to_json : t -> Yojson.Safe.t =
 fun g ->
  let nodes =
    `List
      (G.fold_vertex
         (fun v nodes -> `String (Proc.to_string v) :: nodes)
         g.graph [])
  in
  let edges =
    `List
      (G.fold_edges
         (fun v1 v2 edges ->
           `List [ `String (Proc.to_string v1); `String (Proc.to_string v2) ]
           :: edges)
         g.graph [])
  in
  `Assoc [ ("nodes", nodes); ("edges", edges) ]

let remove_function : InterCfg.pid -> t -> t =
 fun pid callgraph ->
  G.remove_vertex callgraph.graph pid;
  G.remove_vertex callgraph.trans_calls pid;
  callgraph
