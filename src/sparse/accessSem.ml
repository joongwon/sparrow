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
open AbsSem
open BasicDom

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

module MakeGeneric (Sem : AbsSem.GENERIC) = struct
  include Sem
  module Access = Sem.Dom.Access

  let accessof ?(locset = Dom.PowA.empty) :
      program ->
      Node.t ->
      (Node.t -> Dom.t * program -> Dom.t * program) ->
      Dom.t ->
      Dom.Access.info =
   fun program node f mem ->
    Dom.init_access ();
    let _ = f node (mem, program) in
    Dom.return_access ()
end

module Make (Sem : AbsSem.S) = MakeGeneric (struct
  type program = Global.t

  include Sem
end)
