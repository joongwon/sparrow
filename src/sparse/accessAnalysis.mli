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
(** Pre-analysis to compute accessibility *)

(** The access analysis of a program of any skeleton *)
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
(** The access analysis of Sparrow's programs *)

module MakeGeneric
    (P : Skeleton.S)
    (AccessSem : AccessSem.GENERIC with type program = P.t) :
  GENERIC
    with type program = P.t
     and type Dom.t = AccessSem.Dom.t
     and type Loc.t = AccessSem.Dom.A.t
     and type PowLoc.t = AccessSem.Dom.PowA.t
     and type Access.t = AccessSem.Dom.Access.t

module Make (AccessSem : AccessSem.S) :
  S
    with type Dom.t = AccessSem.Dom.t
     and type Loc.t = AccessSem.Dom.A.t
     and type PowLoc.t = AccessSem.Dom.PowA.t
     and type Access.t = AccessSem.Dom.Access.t
