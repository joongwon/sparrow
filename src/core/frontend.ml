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
open Sparrow_cil
open Vocab
module C = Sparrow_cil
module F = Frontc
module E = Errormsg

let files = ref []

let args : string -> unit =
 fun f ->
  if Sys.file_exists f then
    if Filename.check_suffix f ".i" || Filename.check_suffix f ".c" then
      files := f :: !files
    else
      let _ = prerr_endline ("Error: " ^ f ^ ": Not a preprocessed C") in
      exit 1
  else
    let _ = prerr_endline ("Error: " ^ f ^ ": No such file") in
    exit 1

let parseOneFile : string -> C.file =
 fun fname ->
  (* PARSE and convert to CIL *)
  if !Cilutil.printStages then ignore (E.log "Parsing %s\n" fname);
  let cil = F.parse fname () in
  if not (Feature.enabled "epicenter") then Rmtmps.removeUnusedTemps cil;
  cil

let parse : unit -> C.file =
 fun () ->
  match List.map parseOneFile !files with
  | [ one ] -> one
  | [] ->
      prerr_endline "Error: No arguments are given";
      exit 1
  | files ->
      Mergecil.ignore_merge_conflicts := true;
      let merged = Stats.time "merge" (Mergecil.merge files) "merged" in
      if !E.hadErrors then E.s (E.error "There were errors during merging");
      merged

let makeCFGinfo : Sparrow_cil.file -> Sparrow_cil.file =
 fun f ->
  ignore (Partial.calls_end_basic_blocks f);
  ignore (Partial.globally_unique_vids f);
  Sparrow_cil.iterGlobals f (fun glob ->
      match glob with
      | Sparrow_cil.GFun (fd, _) ->
          Sparrow_cil.prepareCFG fd;
          (* jc: blockinggraph depends on this "true" arg *)
          ignore (Sparrow_cil.computeCFGInfo fd true)
      | _ -> ());
  f
