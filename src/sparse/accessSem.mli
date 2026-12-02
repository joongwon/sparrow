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
(** The semantics with its access, of a program of any skeleton *)
module type GENERIC = sig
  include AbsSem.GENERIC

  module Access :
    Access.S with type t = Dom.Access.t and type Info.t = Dom.Access.Info.t

  val accessof :
    ?locset:Dom.PowA.t ->
    program ->
    BasicDom.Node.t ->
    (BasicDom.Node.t -> Dom.t * program -> Dom.t * program) ->
    Dom.t ->
    Access.info
end

module type S = GENERIC with type program := Global.t
(** The semantics with its access, of Sparrow's programs *)

module MakeGeneric (Sem : AbsSem.GENERIC) :
  GENERIC
    with type program = Sem.program
     and type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t
     and type Dom.Access.t = Sem.Dom.Access.t
     and type Dom.Access.Info.t = Sem.Dom.Access.Info.t

module Make (Sem : AbsSem.S) :
  S
    with type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t
     and type Dom.Access.t = Sem.Dom.Access.t
     and type Dom.Access.Info.t = Sem.Dom.Access.Info.t
