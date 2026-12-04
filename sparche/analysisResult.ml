(* The result of an analysis, which sparche saves and sparche-report reads:
   the program, the pre-analysis memory, the inputs and outputs of the sparse
   analysis, and the structs of the common initial sequence rule. *)

open Domain

(* the header guards against a file of another build's format *)
let header = "SPARCHE-RESULT 7 " ^ Sys.ocaml_version

type t = {
  program : IrProgram.t;
  premem : Dom.t;
  inputof : Analysis.Table.t;
  outputof : Analysis.Table.t;
  cis : string list;
}

(* the table of the common initial sequence rule (Domain.Cis) *)
let init_cis (program : IrProgram.t) cis =
  Hashtbl.reset Path.memo;
  if cis <> [] then
    Vocab.my_prerr_endline
      ("common initial sequence: "
      ^ string_of_int (Cis.init program.file cis)
      ^ " structs")

let save path (r : t) =
  let oc = open_out_bin path in
  output_string oc (header ^ "\n");
  Marshal.to_channel oc r [];
  close_out oc

(* the result saved in [path], with the analysis's tables set up as when it
   was saved *)
let load path : t =
  Sparrow_cil.initCIL ();
  let ic = open_in_bin path in
  let h = input_line ic in
  if h <> header then
    failwith (path ^ ": not a result of this build (" ^ h ^ ")");
  let r : t = Marshal.from_channel ic in
  close_in ic;
  init_cis r.program r.cis;
  r
