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
(** Sparse analysis framework *)

(** The sparse analysis of a program of any skeleton *)
module type GENERIC = sig
  type program

  module Dom : InstrumentedMem.S

  module Table :
    MapDom.CPO
      with type t = MapDom.MakeCPO(BasicDom.Node)(Dom).t
       and type A.t = BasicDom.Node.t
       and type B.t = Dom.t

  module Spec :
    Spec.S
      with type Dom.t = Dom.t
       and type Dom.A.t = Dom.A.t
       and type Dom.PowA.t = Dom.PowA.t

  val frame_locals_of :
    (program ->
    defs_at:(BasicDom.Node.t -> Dom.PowA.t) ->
    proc_local:(InterCfg.pid -> Dom.PowA.t) ->
    Dom.PowA.t)
    ref
  (** The program's frame locals (FrameLocal) from the program, the definitions
      of a node and a procedure's proc-local locations, computed after the
      access analysis; none by default. *)

  val variable_of : (Dom.A.t -> (InterCfg.pid * string) option) ref
  (** The procedure and name of the variable a location is rooted at, for the
      def-use routing (SsaDug); the interval instance sets it. *)

  val perform : Spec.t -> program -> program * Table.t * Table.t
end

module type S = GENERIC with type program := Global.t
(** The sparse analysis of Sparrow's programs *)

module MakeGenericWithAccess
    (P : Skeleton.S)
    (Sem : AccessSem.GENERIC with type program = P.t) :
  GENERIC
    with type program = P.t
     and type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t

module MakeGeneric
    (P : Skeleton.S)
    (Sem : AbsSem.GENERIC with type program = P.t) :
  GENERIC
    with type program = P.t
     and type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t

module Make (Sem : AbsSem.S) :
  S
    with type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t

module MakeWithAccess (Sem : AccessSem.S) :
  S
    with type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t
