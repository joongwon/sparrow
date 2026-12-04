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
(** Signature for abstract semantics *)

type update_mode = Weak | Strong

(** The semantics of the programs of a skeleton (Skeleton.S).

    A transfer function ([run]) takes two things besides the memory: the
    specification ([Spec.t]), the read-only context of an analysis, which
    nothing changes during it, whether it is for the framework or for the
    semantics; and the global state ([global], the skeleton's program), which a
    transfer function may update and which the analysis threads from node to
    node, whatever it is for. *)
module type S = sig
  type global

  module Dom : InstrumentedMem.S

  module Spec :
    Spec.S
      with type Dom.t = Dom.t
       and type Dom.A.t = Dom.A.t
       and type Dom.PowA.t = Dom.PowA.t

  val run :
    update_mode ->
    Spec.t ->
    BasicDom.Node.t ->
    Dom.t * global ->
    Dom.t * global

  val initial : Dom.PowA.t -> Dom.t
end
