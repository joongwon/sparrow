(* sparche: the Sparche analysis (SparcheAnalysis) on the sparse analysis
   framework, after its own flow-insensitive pre-analysis. It saves the result
   (SparcheState), on which sparche-report reports. *)

open Sparrow_cil
open BasicDom
open SparcheAnalysis

let save = ref "sparche.state"
let print_ir = ref false
let cis = ref []

let opts =
  [
    ( "-cis",
      Arg.String
        (fun s -> cis := !cis @ String.split_on_char ',' s),
      "S1,S2,... The common initial sequence rule for these structs: a \
       struct's fields that begin like one of them are its fields" );
    ( "-print_ir",
      Arg.Set print_ir,
      " Print the program in the IR (IrProgram) and exit" );
    ( "-save",
      Arg.Set_string save,
      "FILE Save the analysis result for sparche-report here (default: \
       sparche.state)" );
  ]
  @ Options.opts

let analyze () =
  Sparrow_cil.initCIL ();
  let file = Frontend.parse () |> Frontend.makeCFGinfo in
  let program = IrProgram.init file in
  SparcheState.init_cis program !cis;
  let program, premem =
    StepManager.stepf true "Sparche pre-analysis" pre_analysis program
  in
  let program, inputof, outputof =
    StepManager.stepf true "Sparche sparse analysis" do_analysis
      (program, premem)
  in
  let st = { SparcheState.program; premem; inputof; outputof; cis = !cis } in
  StepManager.stepf true ("Save the result to " ^ !save)
    (SparcheState.save !save) st

let () =
  Printexc.record_backtrace true;
  Arg.parse (Arg.align opts) Frontend.args "Usage: sparche [options] files";
  if !print_ir then begin
    Sparrow_cil.initCIL ();
    let program =
      Frontend.parse () |> Frontend.makeCFGinfo |> IrProgram.init
    in
    IrProgram.nodesof program
    |> List.sort Node.compare
    |> List.iter (fun n ->
           Printf.printf "%s %s -> %s\n" (Node.to_string n)
             (IrCfg.Cmd.to_string (IrProgram.cmdof program n))
             (IrCfg.succ (Node.get_cfgnode n)
                (IrProgram.cfgof program (Node.get_pid n))
             |> List.map IntraCfg.Node.to_string
             |> String.concat ","));
    exit 0
  end;
  analyze ()
