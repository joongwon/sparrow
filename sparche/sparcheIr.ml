(* sparche-ir: print the program in the IR of Sparche (IrProgram), each node
   with its command and its successors. *)

open BasicDom

let print (program : IrProgram.t) =
  IrProgram.nodesof program
  |> List.sort Node.compare
  |> List.iter (fun n ->
         Printf.printf "%s %s -> %s\n" (Node.to_string n)
           (IrCfg.Cmd.to_string (IrProgram.cmdof program n))
           (IrCfg.succ (Node.get_cfgnode n)
              (IrProgram.cfgof program (Node.get_pid n))
           |> List.map IntraCfg.Node.to_string
           |> String.concat ","))

let () =
  Printexc.record_backtrace true;
  Arg.parse (Arg.align Options.opts) Frontend.args
    "Usage: sparche-ir [options] files";
  Sparrow_cil.initCIL ();
  Frontend.parse () |> Frontend.makeCFGinfo |> IrProgram.init |> print
