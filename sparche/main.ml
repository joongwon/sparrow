(* sparche: the Sparche analysis (Analysis) on the sparse analysis framework,
   after its own flow-insensitive pre-analysis.  It saves the result
   (AnalysisResult), on which sparche-report reports. *)

open Sparrow_cil
open BasicDom

let save = ref "sparche.result"
let cis = ref []

let opts =
  [
    ( "-cis",
      Arg.String
        (fun s -> cis := !cis @ String.split_on_char ',' s),
      "S1,S2,... The common initial sequence rule for these structs: a \
       struct's fields that begin like one of them are its fields" );
    ( "-save",
      Arg.Set_string save,
      "FILE Save the analysis result for sparche-report here (default: \
       sparche.result)" );
  ]
  @ Options.opts @ Itv.opts

let analyze () =
  Sparrow_cil.initCIL ();
  let file = Frontend.parse () |> Frontend.makeCFGinfo in
  let program = IrProgram.init file in
  AnalysisResult.init_cis program !cis;
  let program, premem =
    StepManager.stepf true "Sparche pre-analysis" Analysis.pre_analysis
      program
  in
  let program, inputof, outputof =
    StepManager.stepf true "Sparche sparse analysis" Analysis.do_analysis
      (program, premem)
  in
  let r = { AnalysisResult.program; premem; inputof; outputof; cis = !cis } in
  StepManager.stepf true ("Save the result to " ^ !save)
    (AnalysisResult.save !save) r

let () =
  Printexc.record_backtrace true;
  Arg.parse (Arg.align opts) Frontend.args "Usage: sparche [options] files";
  analyze ()
