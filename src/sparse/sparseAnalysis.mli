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

(** The sparse analysis of the programs of a skeleton *)
module type S = sig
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
  (** The program's frame locals (locations that leave every call edge of a
      recursive procedure) from the program, the definitions of a node and a
      procedure's proc-local locations, computed after the access analysis;
      none by default. *)

  val variable_of : (Dom.A.t -> (InterCfg.pid * string) option) ref
  (** The procedure and name of the variable a location is rooted at, for the
      def-use routing (SsaDug); none by default. *)

  val flow_sensitive : Dom.PowA.t -> Dom.PowA.t
  (** The locations of a set whose names ([Dom.A.to_string]) contain a match
      of no pattern of [-fi] (Options.fi): the flow-sensitive ones, for
      [Spec.locset_fs]. *)

  val perform : Spec.t -> program -> program * Table.t * Table.t
  (** The analysis of a program; the locations of [Spec.locset] not in
      [Spec.locset_fs] are flow-insensitive: a node reads them from
      [Spec.premem]. *)
end

module MakeWithAccess
    (P : Skeleton.S)
    (Sem : AccessSem.S with type program = P.t) :
  S
    with type program = P.t
     and type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t

module Make (P : Skeleton.S) (Sem : AbsSem.S with type program = P.t) :
  S
    with type program = P.t
     and type Dom.t = Sem.Dom.t
     and type Dom.A.t = Sem.Dom.A.t
     and type Dom.PowA.t = Sem.Dom.PowA.t
     and type Spec.t = Sem.Spec.t
