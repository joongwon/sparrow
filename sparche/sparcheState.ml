(* The saved result of Sparche, which sparche writes and sparche-report reads:
   the program, the pre-analysis memory, the inputs and outputs of the sparse
   analysis, and the structs of the common initial sequence rule. *)

open SparcheDomain
open SparcheAnalysis

(* the header guards against a file of another build's format *)
let header = "SPARROW-SPARCHE-STATE 6 " ^ Sys.ocaml_version

type t = {
  program : IrProgram.t;
  premem : Dom.t;
  inputof : Analysis.Table.t;
  outputof : Analysis.Table.t;
  cis : string list;
}

(* the table of the common initial sequence rule (SparcheAnalysis.Cis) *)
let init_cis (program : IrProgram.t) cis =
  Hashtbl.reset Path.memo;
  if cis <> [] then
    Vocab.my_prerr_endline
      ("common initial sequence: "
      ^ string_of_int (Cis.init program.file cis)
      ^ " structs")

let save path (st : t) =
  let oc = open_out_bin path in
  output_string oc (header ^ "\n");
  Marshal.to_channel oc st [];
  close_out oc

(* the state saved in [path], with the analysis's tables set up as when it was
   saved *)
let load path : t =
  Sparrow_cil.initCIL ();
  let ic = open_in_bin path in
  let h = input_line ic in
  if h <> header then failwith (path ^ ": not a state of this build (" ^ h ^ ")");
  let st : t = Marshal.from_channel ic in
  close_in ic;
  init_cis st.program st.cis;
  st
