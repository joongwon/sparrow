(** The IR of Sparche: a procedure's control-flow graph and its translation from
    CIL (Sparrow's former IR without Sparrow's own code generation, with
    library functions' synthetic bodies) *)

module Node = IntraCfg.Node
module NodeSet = IntraCfg.NodeSet

module Cmd : sig
  type t =
    | Cinstr of Sparrow_cil.instr list
    | Cif of
        Sparrow_cil.exp
        * Sparrow_cil.block
        * Sparrow_cil.block
        * Sparrow_cil.location
    | CLoop of Sparrow_cil.location
    (* final graph has the following cmds only *)
    | Cset of Sparrow_cil.lval * Sparrow_cil.exp * Sparrow_cil.location
    | Calloc of
        Sparrow_cil.lval * Sparrow_cil.exp * Sparrow_cil.typ * Sparrow_cil.location
        (** the lvalue, the count of objects and their type *)
    | Cassume of Sparrow_cil.exp * Sparrow_cil.location
    | Ccall of
        Sparrow_cil.lval option
        * Sparrow_cil.exp
        * Sparrow_cil.exp list
        * Sparrow_cil.location
    | Creturn of Sparrow_cil.exp option * Sparrow_cil.location
    | Cany of Sparrow_cil.lval * Sparrow_cil.location
        (** store any integer in an integer lvalue *)
    | Casm of
        Sparrow_cil.attributes
        * string list
        * (string option * string * Sparrow_cil.lval) list
        * (string option * string * Sparrow_cil.exp) list
        * string list
        * Sparrow_cil.location
    | Cskip

  val fromCilStmt : Sparrow_cil.stmtkind -> t
  val to_string : t -> string
  val location_of : t -> Sparrow_cil.location

  val visit : Sparrow_cil.cilVisitor -> t -> unit
  (** visit the expressions and lvalues of a command of the final graph *)
end

type t
and node = Node.t
and cmd = Cmd.t

val init : Sparrow_cil.fundec -> Sparrow_cil.location -> t
(** the graph of a function *)

val library : Sparrow_cil.varinfo -> t
(** the synthetic body of a library function, of ordinary commands and
    [lv := any]: any integers written through its pointers to non-constant
    integers, and a result of any integer, a shift of a pointer argument or a
    fresh block (or null), or a function pointer argument *)

val generate_global_proc : Sparrow_cil.global list -> Sparrow_cil.fundec -> t
(** the global procedure: the initializers of the globals, then the call to main
*)

val get_pid : t -> string
val get_fd : t -> Sparrow_cil.fundec
val get_formals : t -> Sparrow_cil.varinfo list
val get_scc_list : t -> node list list
val nodesof : t -> node list
val entryof : t -> node
val exitof : t -> node
val callof : node -> t -> node
val returnof : node -> t -> node
val is_entry : node -> bool
val is_exit : node -> bool
val is_callnode : node -> t -> bool
val is_returnnode : node -> t -> bool
val is_inside_loop : node -> t -> bool
val find_cmd : node -> t -> cmd
val unreachable_node : t -> NodeSet.t
val compute_dom : t -> t
val compute_scc : t -> t
val fold_node : (node -> 'a -> 'a) -> t -> 'a -> 'a
val fold_edges : (node -> node -> 'a -> 'a) -> t -> 'a -> 'a

(** {2 Predecessors and Successors} *)

val pred : node -> t -> node list
val succ : node -> t -> node list

(** {2 Graph Manipulation} *)

val add_cmd : node -> cmd -> t -> t
val remove_node : node -> t -> t

(** {2 Dominators} *)

val dom_fronts : node -> t -> NodeSet.t
val children_of_dom_tree : node -> t -> NodeSet.t
val parent_of_dom_tree : node -> t -> node option

(** {2 Print} *)

val print_dot : out_channel -> t -> unit
val to_json : t -> Yojson.Safe.t
