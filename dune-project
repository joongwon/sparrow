(lang dune 2.1)
(name sparrow)
(generate_opam_files true)

(package
 (name sparrow)
 (synopsis "A sparse analysis framework and Sparche, an analyzer for C on it")
 (description "Sparrow's sparse analysis framework and Sparche, the archetype of sparse analysis, from which analyzers for other languages are to be derived.")
 (depends
  (ocaml (and (>= 4.04.0) (< 5)))
  (dune (>= 2.1))
  batteries
  ocamlgraph
  yojson
  ppx_compare
  ppx_deriving
  goblint-cil))
