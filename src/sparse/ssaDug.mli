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
module type S = sig
  module Access : Access.S
  module DUGraph : Dug.S
  module PowLoc : PowDom.CPO

  type loc
  type program

  val make :
    frame_locals:PowLoc.t ->
    variable:(loc -> (InterCfg.pid * string) option) ->
    program * Access.t * PowLoc.t ->
    DUGraph.t
  (** The def-use graph of the whole program: the routing of the locations
      without a single definition through the def-use chains (the edges of a
      call carry the callee's reach, without the frame locals and the variables
      ([variable]: the procedure and name of the variable a location is rooted
      at) of the procedures no activation of which is live at the call), the
      single definitions' edges and the bypass of every node *)
end

module Make
    (P : Skeleton.S)
    (DUGraph : Dug.S)
    (Access :
      Access.S
        with type Loc.t = DUGraph.Loc.t
         and type PowLoc.t = DUGraph.PowLoc.t) :
  S
    with type Access.t = Access.t
     and type DUGraph.t = DUGraph.t
     and type PowLoc.t = DUGraph.PowLoc.t
     and type loc = DUGraph.Loc.t
     and type program = P.t
