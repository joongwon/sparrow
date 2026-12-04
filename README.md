# Sparche

Sparche (pronounced like "spark") is the archetype of sparse analysis, from
which analyzers for other languages are to be derived. It analyzes C programs
on the sparse analysis framework of [Sparrow][sparrow], the static analyzer for
C from which this repository started.

- `sparse/`: the `sparse` library, the sparse analysis framework (def-use
  graph, worklist, fixpoint), parameterized by a program skeleton
  (`Skeleton.S`) and an abstract semantics (`AbsSem.S`), with its utilities,
  domains and the nodes of programs; it does not depend on CIL
- `itv/`: the `itv` library, the interval domain
- `sparche/`: the Sparche analyzer: the C front end (`c/`), Sparche's IR of a
  C program and its translation from CIL (`ir/`), the analysis and its
  programs

## Dependencies

- [OCaml][] >= 4.04.0, < 5
- [Batteries][], [goblint-cil][], [Ocamlgraph][], [Yojson][],
  [Ppx_compare][], [Ppx_deriving][]

## Build

```sh
$ opam install . --deps-only
$ dune build
```

## Run

```sh
# analyze preprocessed C files and save the result (default: sparche.result)
$ dune exec sparche -- [-cis S1,S2] [-save FILE] files...
# report on a saved result
$ dune exec sparche-report -- [-dump | -dump_proc NAME] FILE
# print the program in the IR
$ dune exec sparche-ir -- files...
```

[sparrow]: https://github.com/ropas/sparrow
[OCaml]: http://caml.inria.fr
[Batteries]: http://batteries.forge.ocamlcore.org
[goblint-cil]: https://github.com/goblint/cil
[Ocamlgraph]: http://ocamlgraph.lri.fr/index.en.html
[Yojson]: https://github.com/ocaml-community/yojson
[Ppx_compare]: https://github.com/janestreet/ppx_compare
[Ppx_deriving]: https://github.com/ocaml-ppx/ppx_deriving
