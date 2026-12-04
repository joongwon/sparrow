(* The IR of Sparche: a procedure's control-flow graph and its translation
   from CIL.

   It started as Sparrow's IR (the CFG of Sparrow's IntraCfg, since removed)
   without Sparrow's own code generation:
   - no allocation of declared arrays and structures (Calloc of a static
     block, with the loops for nested arrays and the assignments of their
     pointers to array lvalues): arrays and structures are inline;
   - no string allocation (Csalloc and its temporaries): a string literal
     stays a CIL constant;
   - no function allocation (Cfalloc): a function name is a CIL expression;
   - no calls of sparrow_arg and sparrow_opt for the arguments of main;
   - malloc and alloca become an allocation of a count of objects of a type,
     read off the size as Sparrow reads it, without the nested allocations of
     the fields of a structure and without retyping the lvalue (the
     allocation may fail and store null, in the semantics);
   - no merging of array initializations into sparrow_array_init calls;
   - the global procedure runs the initializers of the globals only, without
     their storage, zero initialization and functions;
   - a library function (declared, not defined) has a synthetic body of
     ordinary commands and [lv := any] (Cany), as the document allows.
   The nodes are IntraCfg.Node, the identity of nodes the sparse framework
   takes. *)

open Vocab
open Sparrow_cil
open CilHelper
open Printf
module Node = IntraCfg.Node
module NodeSet = IntraCfg.NodeSet

module Cmd = struct
  type t =
    | Cinstr of instr list
    | Cif of exp * block * block * location
    | CLoop of location
    (* final graph has the following cmds only *)
    | Cset of lval * exp * location
    | Calloc of lval * exp * typ * location
      (* the lvalue, the count of objects and their type *)
    | Cassume of exp * location
    | Ccall of lval option * exp * exp list * location
    | Creturn of exp option * location
    | Cany of lval * location (* store any integer *)
    | Casm of
        attributes
        * string list
        * (string option * string * lval) list
        * (string option * string * exp) list
        * string list
        * location
    | Cskip

  let fromCilStmt : Sparrow_cil.stmtkind -> t =
   fun s ->
    match s with
    | Instr instrs -> Cinstr instrs
    | If (exp, b1, b2, loc, _) -> Cif (exp, b1, b2, loc)
    | Loop (_, loc, _, _, _) -> CLoop loc
    | Return (expo, loc, _) -> Creturn (expo, loc)
    | _ -> Cskip

  let to_string : t -> string =
   fun c ->
    match c with
    | Cinstr instrs -> s_instrs instrs
    | Cset (lv, e, _) -> "set(" ^ s_lv lv ^ "," ^ s_exp e ^ ")"
    | Calloc (lv, e, t, _) ->
        "alloc(" ^ s_lv lv ^ "," ^ s_exp e ^ "," ^ s_type t ^ ")"
    | Ccall (Some lv, fexp, params, _) ->
        s_lv lv ^ ":= call(" ^ s_exp fexp ^ ", " ^ s_exps params ^ ")"
    | Ccall (None, fexp, params, _) ->
        "call(" ^ s_exp fexp ^ s_exps params ^ ")"
    | Creturn (Some e, _) -> "return " ^ s_exp e
    | Creturn (None, _) -> "return"
    | Cany (lv, _) -> s_lv lv ^ " := any"
    | Cif (e, b1, b2, loc) -> "if"
    | Cassume (e, loc) -> "assume(" ^ s_exp e ^ ")"
    | CLoop _ -> "loop"
    | Casm _ -> "asm"
    | Cskip -> "skip"

  let location_of : t -> Sparrow_cil.location =
   fun c ->
    match c with
    | Cset (_, _, l) | Calloc (_, _, _, l) | Ccall (_, _, _, l) -> l
    | Creturn (_, l) | Cany (_, l) -> l
    | Cassume (_, l) -> l
    | _ -> Sparrow_cil.locUnknown

  let visit : cilVisitor -> t -> unit =
   fun v c ->
    let exp e = ignore (visitCilExpr v e)
    and lval lv = ignore (visitCilLval v lv) in
    match c with
    | Cset (lv, e, _) | Calloc (lv, e, _, _) ->
        lval lv;
        exp e
    | Cassume (e, _) | Creturn (Some e, _) -> exp e
    | Cany (lv, _) -> lval lv
    | Ccall (lvo, f, args, _) ->
        Option.iter lval lvo;
        exp f;
        List.iter exp args
    | Casm (_, _, outs, ins, _, _) ->
        List.iter (fun (_, _, lv) -> lval lv) outs;
        List.iter (fun (_, _, e) -> exp e) ins
    | Cinstr _ | Cif _ | CLoop _ | Creturn (None, _) | Cskip -> ()
end

type node = Node.t
type cmd = Cmd.t

module G = Graph.Persistent.Digraph.ConcreteBidirectional (Node)
module Merge = Graph.Merge.P (G)
module Scc = Graph.Components.Make (G)

module GDom = struct
  module V = Node

  type t = G.t

  let empty () = G.empty
  let fromG g = g
  let pred = G.pred
  let succ = G.succ
  let fold_vertex = G.fold_vertex
  let iter_vertex = G.iter_vertex
  let iter_succ = G.iter_succ
  let nb_vertex = G.nb_vertex
  let add_edge g a b = G.add_edge g a b
end

module Dom = Graph.Dominator.Make_graph (GDom)

type t = {
  fd : Sparrow_cil.fundec;
  graph : G.t;
  cmd_map : (node, cmd) BatMap.t;
  dom_fronts : dom_fronts;
  dom_tree : dom_tree;
  scc_list : node list list;
}

and dom_fronts = (Node.t, NodeSet.t) BatMap.t
and dom_tree = G.t

let empty : Sparrow_cil.fundec -> t =
 fun fd ->
  {
    fd;
    graph = G.empty;
    cmd_map = BatMap.empty;
    dom_fronts = BatMap.empty;
    dom_tree = G.empty;
    scc_list = [];
  }

let get_pid : t -> string = fun g -> g.fd.svar.vname
let get_fd : t -> Sparrow_cil.fundec = fun g -> g.fd
let get_formals : t -> Sparrow_cil.varinfo list = fun g -> g.fd.sformals
let get_scc_list : t -> node list list = fun g -> g.scc_list

let children_of_dom_tree node g =
  NodeSet.remove node (NodeSet.of_list (G.succ g.dom_tree node))

let parent_of_dom_tree node g =
  match G.pred g.dom_tree node with
  | [] -> None
  | [ p ] -> Some p
  | _ -> raise (Failure "IrCfg.parent_of_dom_tree: fatal")

let dom_fronts node g = BatMap.find node g.dom_fronts

let nodesof : t -> node list =
 fun g -> G.fold_vertex (fun x l -> x :: l) g.graph []

let add_edge : node -> node -> t -> t =
 fun n1 n2 g -> { g with graph = G.add_edge g.graph n1 n2 }

let add_node : node -> t -> t =
 fun n g -> { g with graph = G.add_vertex g.graph n }

let find_cmd : node -> t -> cmd =
 fun n g ->
  try
    if n = Node.entry || n = Node.exit then Cmd.Cskip
    else BatMap.find n g.cmd_map
  with _ -> raise (Failure ("Can't find cmd of " ^ Node.to_string n))

let add_cmd : node -> cmd -> t -> t =
 fun n c g -> { g with cmd_map = BatMap.add n c g.cmd_map }

let add_node_with_cmd : node -> cmd -> t -> t =
 fun n c g -> g |> add_node n |> add_cmd n c

let remove_edge : node -> node -> t -> t =
 fun n1 n2 g -> { g with graph = G.remove_edge g.graph n1 n2 }

let remove_node : node -> t -> t =
 fun n g ->
  {
    g with
    graph = G.remove_vertex g.graph n;
    cmd_map = BatMap.remove n g.cmd_map;
    dom_fronts = BatMap.remove n g.dom_fronts;
    dom_tree = G.remove_vertex g.dom_tree n;
  }

(* should be used only after all Sparrow_cil nodes are made *)
let add_new_node : node -> cmd -> node -> t -> t =
 fun n cmd s g ->
  let new_node = Node.make () in
  (add_cmd new_node cmd >>> remove_edge n s >>> add_edge n new_node
 >>> add_edge new_node s)
    g

(* TODO: optimize G.pred *)
let pred : node -> t -> node list = fun n g -> G.pred g.graph n
let succ : node -> t -> node list = fun n g -> G.succ g.graph n
let fold_node f g a = G.fold_vertex f g.graph a
let fold_edges f g a = G.fold_edges f g.graph a
let is_entry : node -> bool = fun node -> Node.equal node Node.entry
let is_exit : node -> bool = fun node -> Node.equal node Node.exit

let is_callnode : node -> t -> bool =
 fun n g -> match find_cmd n g with Cmd.Ccall _ -> true | _ -> false

(* A node is a return node iff it is the (unique) successor of its (unique)
   predecessor, a call node. *)
let is_returnnode : node -> t -> bool =
 fun n g ->
  match pred n g with
  | [ c ] -> (
      is_callnode c g && match succ c g with [ r ] -> r = n | _ -> false)
  | _ -> false

let entryof _ = Node.entry
let exitof _ = Node.exit

let returnof : node -> t -> node =
 fun n g ->
  if is_callnode n g then (
    assert (List.length (succ n g) = 1);
    List.hd (succ n g))
  else failwith "IrCfg.returnof: given node is not a call-node"

let is_inside_loop : node -> t -> bool =
 fun n g ->
  List.exists (fun scc -> List.length scc > 1 && List.mem n scc) g.scc_list

(* A return node's call is its single predecessor; other nodes are searched. *)
let callof : node -> t -> node =
 fun r g ->
  if is_returnnode r g then List.hd (pred r g)
  else
    try
      (* returnof asserts succ-length = 1; a malformed call-node elsewhere must
       not abort the search for r's own call-node, so swallow it per candidate. *)
      List.find
        (fun c -> is_callnode c g && try returnof c g = r with _ -> false)
        (nodesof g)
    with _ -> failwith "IrCfg.callof: given node may not be a return-node"

let generate_assumes : t -> t =
 fun g ->
  try
    fold_node
      (fun n g ->
        match find_cmd n g with
        | Cmd.Cif (e, tb, fb, loc) ->
            let succs = succ n g in
            (* successors of if-node *)
            let _ = assert (List.length succs = 1 || List.length succs = 2) in
            if List.length succs = 2 then (* normal case *)
              let s1, s2 = (List.nth succs 0, List.nth succs 1) in
              let tbn, fbn =
                (* true-branch node, false-branch node *)
                match (tb.bstmts, fb.bstmts) with
                | [], [] -> (s1, s2)
                | t :: l, _ -> if t.sid = Node.id s1 then (s1, s2) else (s2, s1)
                | _, t :: l -> if t.sid = Node.id s2 then (s1, s2) else (s2, s1)
              in
              let tassert = Cmd.Cassume (e, loc) in
              let fassert =
                Cmd.Cassume (UnOp (LNot, e, Sparrow_cil.typeOf e), loc)
              in
              (add_new_node n fassert fbn >>> add_new_node n tassert tbn) g
            else
              (* XXX : when if-statement has only one successor.
                        seems to happen inside dead code *)
              let tbn = List.nth succs 0 in
              let tassert = Cmd.Cassume (e, loc) in
              add_new_node n tassert tbn g
        | _ -> g)
      g g
  with _ -> assert false

(* If and Loop are unnecessary in cfg *)
let remove_if_loop : t -> t =
 fun g ->
  fold_node
    (fun n g ->
      match find_cmd n g with
      | Cmd.Cif _ | Cmd.CLoop _ -> add_cmd n Cmd.Cskip g
      | _ -> g)
    g g

(* remove all nodes s.t. n1 -> empty_node -> n2 *)
let remove_empty_nodes : t -> t =
 fun g ->
  fold_node
    (fun n g ->
      if
        find_cmd n g = Cmd.Cskip
        && List.length (succ n g) = 1
        && List.length (pred n g) = 1
      then
        let p = List.nth (pred n g) 0 in
        let s = List.nth (succ n g) 0 in
        g |> remove_node n |> add_edge p s
      else g)
    g g

(* split instructions into set/call/asm *)
let flatten_instructions : t -> t =
 fun g ->
  fold_node
    (fun n g ->
      match find_cmd n g with
      | Cmd.Cinstr instrs when instrs <> [] ->
          let cmds =
            List.map
              (fun i ->
                match i with
                | Set (lv, e, loc, _) -> Cmd.Cset (lv, e, loc)
                | Call (lvo, f, args, loc, _) -> Cmd.Ccall (lvo, f, args, loc)
                | Asm (a, b, c, d, e, f) -> Cmd.Casm (a, b, c, d, e, f)
                | VarDecl _ -> Cmd.Cskip)
              instrs
          in
          let pairs = List.map (fun c -> (Node.make (), c)) cmds in
          let first, _ = List.nth pairs 0 in
          let last, _ = List.nth pairs (List.length pairs - 1) in
          let preds, succs = (pred n g, succ n g) in
          g
          |> (fun g ->
          (* add nodes in instrs *)
          List.fold_left (fun g (n, c) -> add_node_with_cmd n c g) g pairs)
          |> (fun g ->
          (* connect edges between instrs *)
          fst
            (List.fold_left
               (fun (g, p) (n, c) -> (add_edge p n g, n))
               (g, n) pairs))
          |> list_fold (fun p -> add_edge p first) preds
          |> list_fold (fun s -> add_edge last s) succs
          |> remove_node n
      | Cmd.Cinstr [] -> add_cmd n Cmd.Cskip g
      | _ -> g)
    g g

(* The count and the type of the objects of an allocation of [size] bytes,
   read off as Sparrow reads it: 1 object of type T for sizeof(T), e' for
   sizeof(T) * e' (or e' * sizeof(T)), and otherwise [size] characters. *)
let alloc_of size =
  let rec strip = function CastE (_, _, e) -> strip e | e -> e in
  let sizeof e =
    match strip e with
    | SizeOf t -> Some t
    | SizeOfE e -> Some (typeOf e)
    | _ -> None
  in
  match sizeof size with
  | Some t -> (Sparrow_cil.one, t)
  | None -> (
      match strip size with
      | BinOp (Mult, a, b, _) -> (
          match (sizeof a, sizeof b) with
          | Some t, _ -> (b, t)
          | None, Some t -> (a, t)
          | None, None -> (size, charType))
      | _ -> (size, charType))

(** malloc and alloca become an allocation *)
let transform_allocs : t -> t =
 fun g ->
  fold_node
    (fun n g ->
      match find_cmd n g with
      | Cmd.Ccall (Some lv, Lval (Var varinfo, _), size :: _, loc) ->
          let name = SourceName.of_varinfo varinfo in
          if name = "malloc" || name = "__builtin_alloca" then
            let count, typ = alloc_of size in
            add_cmd n (Cmd.Calloc (lv, count, typ, loc)) g
          else g
      | _ -> g)
    g g

(** A direct call never returns when the callee is upstream's [exit] or [abort],
    or when its declaration carries the C11 [_Noreturn] specifier or the GNU
    [noreturn] attribute. CIL strips the underscores of [__noreturn__] and
    stores this name attribute on the varinfo (merging unions the attributes of
    every declaration); the function type is also checked, as CIL's own
    fall-through test does for indirect calls. *)
let is_noreturn_callee : varinfo -> bool =
 fun varinfo ->
  (let name = SourceName.of_varinfo varinfo in
   name = "exit" || name = "abort")
  || hasAttribute "noreturn" varinfo.vattr
  || hasAttribute "noreturn" (typeAttrs varinfo.vtype)

(** for each call-node, insert a corresponding return-node *)
let insert_return_nodes : t -> t =
 fun g ->
  List.fold_left
    (fun g c ->
      match find_cmd c g with
      | Cmd.Ccall (_, Lval (Var varinfo, _), _, _)
        when is_noreturn_callee varinfo ->
          let r = returnof c g in
          let n = Node.make () in
          remove_edge c r g |> add_cmd n Cmd.Cskip |> add_edge c n
      | Cmd.Ccall (_, _, _, _) ->
          let r = returnof c g in
          add_new_node c Cmd.Cskip r g
      | _ -> g)
    g (nodesof g)

(** before each exit-node, insert a return cmd if there is not *)
let insert_return_before_exit : t -> t =
 fun g ->
  let add_return node acc =
    match find_cmd node g with
    | Cmd.Creturn _ -> acc
    | _ -> add_new_node node (Cmd.Creturn (None, locUnknown)) Node.exit acc
  in
  (* A never-returning function (e.g. an infinite loop, or a body that only
     exit()s/abort()s) has no node flowing to EXIT, so EXIT is never added to
     the graph -- guard against asking ocamlgraph for the predecessors of a
     vertex that is not present. *)
  if G.mem_vertex g.graph Node.exit then
    list_fold add_return (pred Node.exit g) g
  else g

let compute_dom : t -> t =
 fun g ->
  let dom_functions = Dom.compute_all (GDom.fromG g.graph) Node.entry in
  let dom_tree =
    List.fold_left
      (fun dom_tree node ->
        List.fold_left
          (fun dom_tree child -> G.add_edge dom_tree node child)
          dom_tree
          (dom_functions.Dom.dom_tree node))
      G.empty (nodesof g)
  in
  let dom_fronts =
    List.fold_left
      (fun dom_fronts node ->
        BatMap.add node
          (NodeSet.of_list (dom_functions.Dom.dom_frontier node))
          dom_fronts)
      BatMap.empty (nodesof g)
  in
  { g with dom_tree; dom_fronts }

let compute_scc : t -> t = fun g -> { g with scc_list = Scc.scc_list g.graph }

let rec process_init :
    Sparrow_cil.fundec ->
    Sparrow_cil.lval ->
    Sparrow_cil.init ->
    Sparrow_cil.location ->
    node ->
    t ->
    node * t =
 fun fd lv i loc entry g ->
  match i with
  | SingleInit exp ->
      let new_node = Node.make () in
      let cmd = Cmd.Cset (lv, exp, loc) in
      let g = add_edge entry new_node (add_cmd new_node cmd g) in
      (new_node, g)
  | CompoundInit (typ, ilist) ->
      List.fold_left
        (fun (node, g) (offset, init) ->
          let lv = Sparrow_cil.addOffsetLval offset lv in
          process_init fd lv init loc node g)
        (entry, g) ilist

let get_main_dec :
    Sparrow_cil.global list ->
    (Sparrow_cil.fundec * Sparrow_cil.location) option =
 fun globals ->
  List.fold_left
    (fun s g ->
      match g with
      | Sparrow_cil.GFun (fundec, loc) when fundec.svar.vname = "main" ->
          Some (fundec, loc)
      | _ -> s)
    None globals

let init : Sparrow_cil.fundec -> Sparrow_cil.location -> t =
 fun fd loc ->
  let entry = Node.fromCilStmt (List.nth fd.sallstmts 0) in
  let g =
    (* add nodes *)
    (list_fold
       (fun s ->
         add_node_with_cmd (Node.fromCilStmt s) (Cmd.fromCilStmt s.skind))
       fd.sallstmts
    >>>
    (* add edges *)
    list_fold
      (fun stmt ->
        list_fold
          (fun succ -> add_edge (Node.fromCilStmt stmt) (Node.fromCilStmt succ))
          stmt.succs)
      fd.sallstmts)
      (empty fd)
  in
  let g = add_edge Node.entry entry g in
  let nodes = nodesof g in
  let lasts = List.filter (fun n -> succ n g = []) nodes in
  g
  |> list_fold (fun last -> add_edge last Node.exit) lasts
  |> generate_assumes |> flatten_instructions |> remove_if_loop
  |> transform_allocs |> remove_empty_nodes |> insert_return_nodes
  |> insert_return_before_exit

(** The synthetic body of a library function [f], made of ordinary commands
    and [lv := any]:
    - it writes any integer through every argument that points to a
      non-constant integer, [*p := any];
    - an integer (or floating-point) result is any integer, [x := any;
      return x];
    - a data pointer result is a pointer argument shifted by any offset, or a
      fresh uninitialized block of any size or null: [x := any], then for each
      pointer argument [a], [q := (T * )((char * )a + x)], and [assume(x > 0);
      q := alloc_T(x)], then [return q] (for [void *], T is char);
    - a function pointer result is a function pointer argument of its type,
      or null;
    - a structure result has any integer in each integer field (not in
      arrays), and its other fields uninitialized.
    Its formals are made from its prototype, named after their position when
    it names none. *)
let library : Sparrow_cil.varinfo -> t =
 fun f ->
  let fd = emptyFunction f.vname in
  (match unrollType f.vtype with
  | TFun (rt, Some args, va, a) ->
      let args =
        List.mapi
          (fun i (n, t, a) -> ((if n = "" then "arg" ^ string_of_int i else n), t, a))
          args
      in
      setFunctionTypeMakeFormals fd (TFun (rt, Some args, va, a))
  | _ -> (* no prototype: no formals *) fd.svar.vtype <- f.vtype);
  let rtype =
    match unrollType f.vtype with TFun (t, _, _, _) -> t | _ -> voidType
  in
  let loc = f.vdecl in
  let var v = (Var v, NoOffset) in
  (* a chain of new nodes with the commands after [prev]; its last node *)
  let chain prev cmds g =
    List.fold_left
      (fun (prev, g) cmd ->
        let n = Node.make () in
        (n, g |> add_node_with_cmd n cmd |> add_edge prev n))
      (prev, g) cmds
  in
  let is_int t = match unrollType t with TInt _ | TEnum _ | TFloat _ -> true | _ -> false in
  (* writes through the pointers to non-constant integers *)
  let writes =
    List.filter_map
      (fun (x : varinfo) ->
        match unrollType x.vtype with
        | TPtr (pt, _)
          when is_int pt && not (hasAttribute "const" (typeAttrs pt)) ->
            Some (Cmd.Cany ((Mem (Lval (var x)), NoOffset), loc))
        | _ -> None)
      fd.sformals
  in
  let last, g = chain Node.entry writes (empty fd) in
  let return prev e g =
    let r, g = chain prev [ Cmd.Creturn (e, loc) ] g in
    add_edge r Node.exit g
  in
  match unrollType rtype with
  | TVoid _ -> return last None g
  | TPtr (pt, _) when isFunctionType pt ->
      let q = makeLocalVar fd "q" rtype in
      let sources =
        List.filter_map
          (fun (x : varinfo) ->
            if typeSig x.vtype = typeSig rtype then Some (Lval (var x)) else None)
          fd.sformals
        @ [ CastE (Explicit, rtype, zero) ]
      in
      let join = Node.make () in
      let g = add_node_with_cmd join Cmd.Cskip g in
      List.fold_left
        (fun g e ->
          let n, g = chain last [ Cmd.Cset (var q, e, loc) ] g in
          add_edge n join g)
        g sources
      |> return join (Some (Lval (var q)))
  | TPtr (pt, _) ->
      let x = makeLocalVar fd "x" intType and q = makeLocalVar fd "q" rtype in
      let elt = if isVoidType pt then charType else pt in
      let last, g = chain last [ Cmd.Cany (var x, loc) ] g in
      let join = Node.make () in
      let g = add_node_with_cmd join Cmd.Cskip g in
      let shifts =
        List.filter_map
          (fun (a : varinfo) ->
            match unrollType a.vtype with
            | TPtr (apt, _) when not (isFunctionType apt) ->
                Some
                  [
                    Cmd.Cset
                      ( var q,
                        CastE
                          ( Explicit,
                            rtype,
                            BinOp
                              ( PlusPI,
                                CastE (Explicit, charPtrType, Lval (var a)),
                                Lval (var x),
                                charPtrType ) ),
                        loc );
                  ]
            | _ -> None)
          fd.sformals
      in
      let alloc =
        [
          Cmd.Cassume (BinOp (Gt, Lval (var x), zero, intType), loc);
          Cmd.Calloc (var q, Lval (var x), elt, loc);
        ]
      in
      List.fold_left
        (fun g cmds ->
          let n, g = chain last cmds g in
          add_edge n join g)
        g (alloc :: shifts)
      |> return join (Some (Lval (var q)))
  | TComp _ ->
      let x = makeLocalVar fd "x" rtype in
      (* the integer fields, outside arrays *)
      let rec fields lv t =
        match unrollType t with
        | TComp (ci, _) ->
            List.concat_map
              (fun fi -> fields (addOffsetLval (Field (fi, NoOffset)) lv) fi.ftype)
              ci.cfields
        | t when is_int t -> [ Cmd.Cany (lv, loc) ]
        | _ -> []
      in
      let last, g = chain last (fields (var x) rtype) g in
      return last (Some (Lval (var x))) g
  | _ ->
      let x = makeLocalVar fd "x" rtype in
      let last, g = chain last [ Cmd.Cany (var x, loc) ] g in
      return last (Some (Lval (var x))) g

(* The global procedure: the initializers of the globals, in order, then the
   call to main.

   Every variable is initialized once, as in Sparrow (IntraCfg): the CIL
   merge keeps a tentative definition that comes first in the merge order
   and also the later initialized definition of the same variable, and both
   carry the shared varinfo's initializer; only the second, the initialized
   definition, runs it. *)
let generate_global_proc : Sparrow_cil.global list -> Sparrow_cil.fundec -> t =
 fun globals fd ->
  (* the definition (global index) that initializes a variable defined more
     than once in the whole program: the second, its initialized definition *)
  let constructing = Hashtbl.create 17 in
  let occurrences = Hashtbl.create 257 in
  List.iteri
    (fun index global ->
      match global with
      | Sparrow_cil.GVar (variable, _, _) ->
          let name = variable.Sparrow_cil.vname in
          let count =
            Option.value (Hashtbl.find_opt occurrences name) ~default:0
          in
          Hashtbl.replace occurrences name (count + 1);
          if count = 1 then Hashtbl.replace constructing name index
      | _ -> ())
    globals;
  let constructs (variable : Sparrow_cil.varinfo) gidx =
    match Hashtbl.find_opt constructing variable.vname with
    | None -> true
    | Some index -> index = gidx
  in
  let term, g =
    List.fold_left
      (fun ((node, g) as acc) (global, gidx) ->
        match global with
        | Sparrow_cil.GVar (variable, { init = Some init }, location)
          when constructs variable gidx ->
            process_init fd (Sparrow_cil.var variable) init location node g
        | _ -> acc)
      (Node.entry, empty fd)
      (List.mapi (fun gidx global -> (global, gidx)) globals)
  in
  let main_dec, main_loc =
    match get_main_dec globals with
    | Some (d, l) -> (d, l)
    | _ ->
        prerr_endline "Error: main not Found";
        exit 1
  in
  let call_node = Node.make () in
  let call_cmd =
    Cmd.Ccall (None, Lval (Var main_dec.svar, NoOffset), [], main_loc)
  in
  g |> add_cmd call_node call_cmd |> add_edge term call_node
  |> add_edge call_node Node.exit
  |> generate_assumes |> flatten_instructions |> remove_if_loop
  |> remove_empty_nodes |> insert_return_nodes

let unreachable_node : t -> NodeSet.t =
 fun g ->
  let all_nodes = NodeSet.of_list (nodesof g) in
  let rec remove_reachable_node' work acc =
    if NodeSet.is_empty work then acc
    else
      let node, work = NodeSet.pop work in
      if NodeSet.mem node acc then
        let acc = NodeSet.remove node acc in
        let succs = NodeSet.remove node (NodeSet.of_list (succ node g)) in
        let work = NodeSet.union work succs in
        remove_reachable_node' work acc
      else remove_reachable_node' work acc
  in
  remove_reachable_node' (NodeSet.singleton Node.entry) all_nodes

let print_dot : out_channel -> t -> unit =
 fun chan g ->
  fprintf chan "digraph %s {\n" g.fd.svar.vname;
  fprintf chan "{\n";
  fprintf chan "node [shape=box]\n";
  G.iter_vertex
    (fun v ->
      fprintf chan "%s [label=\"%s: %s\" %s]\n" (Node.to_string v)
        (Node.to_string v)
        (Cmd.to_string (find_cmd v g))
        (if is_callnode v g then "style=filled color=grey" else ""))
    g.graph;
  fprintf chan "}\n";
  G.iter_edges
    (fun v1 v2 ->
      fprintf chan "%s -> %s\n" (Node.to_string v1) (Node.to_string v2))
    g.graph;
  fprintf chan "}\n"

module Json = Yojson.Safe

let to_json : t -> Json.t =
 fun g ->
  let nodes =
    `Assoc
      (G.fold_vertex
         (fun v nodes ->
           ( Node.to_string v,
             `List
               [
                 `String (Cmd.to_string (find_cmd v g));
                 `Bool false;
                 `Bool (is_callnode v g);
               ] )
           :: nodes)
         g.graph [])
  in
  let edges =
    `List
      (G.fold_edges
         (fun v1 v2 edges ->
           `List [ `String (Node.to_string v1); `String (Node.to_string v2) ]
           :: edges)
         g.graph [])
  in
  `Assoc [ ("nodes", nodes); ("edges", edges) ]
