(* Sparrow's program as the skeleton of the sparse analysis framework: the
   global state (Global.t) with its inter-procedural CFG and call graph. *)

type t = Global.t
type cfg = IntraCfg.t

let pids (global : t) = InterCfg.pidsof global.icfg
let fold_cfgs f (global : t) a = InterCfg.fold_cfgs f global.icfg a
let cfg (global : t) pid = InterCfg.cfgof global.icfg pid

let formals (global : t) pid =
  List.map
    (fun (v : Sparrow_cil.varinfo) -> v.vname)
    (InterCfg.argsof global.icfg pid)

let cfg_pid = IntraCfg.get_pid
let cfg_nodes = IntraCfg.nodesof
let cfg_succ = IntraCfg.succ
let dom_fronts = IntraCfg.dom_fronts
let dom_children = IntraCfg.children_of_dom_tree
let nodes (global : t) = InterCfg.nodesof global.icfg
let start (_ : t) = InterCfg.start_node
let entry (global : t) pid = InterCfg.entryof global.icfg pid
let exit (global : t) pid = InterCfg.exitof global.icfg pid
let call_nodes (global : t) = InterCfg.callnodesof global.icfg
let is_call node (global : t) = InterCfg.is_callnode node global.icfg
let callees node (global : t) = InterCfg.get_callees node global.icfg
let is_return node (global : t) = InterCfg.is_returnnode node global.icfg
let return_of_call node (global : t) = InterCfg.returnof node global.icfg
let call_of_return node (global : t) = InterCfg.callof node global.icfg

let trans_callees pid (global : t) =
  CallGraph.trans_callees pid global.callgraph

let is_rec pid global = Global.is_rec pid global

let to_json (global : t) =
  [
    ("callgraph", CallGraph.to_json global.callgraph);
    ("cfgs", InterCfg.to_json global.icfg);
  ]
