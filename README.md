# Sparrow

Sparrow is a state-of-the-art static analyzer that aims to verify the absence
of fatal bugs in C source. Sparrow is designed based on the Abstract Interpretation 
framework and the analysis is sound in design. Sparrow adopts a number of well-founded 
static analysis techniques for scalability, precision, and user convenience.
This is the academic version of Sparrow that is different from the [commercial version][fasoo].

## Sparrow Dependencies
To build Sparrow, you need
-   [OCaml][] >= 5.3.0
-   [OPAM][] >= 2.0
-   [Dune][] >= 2.1
-   [Batteries][]
-   [goblint-cil][] = 2.1.1
-   [Ocamlgraph][]
-   [Apron][]
-   [Yojson][]
-   [pyml][]
-   [Ppx_compare][]
-   [Ppx_deriving][]

Optionally, you need the following prerequisites to use machine-learning features
(see `requirements.txt`)
-   [Python][] 3
-   [Scikit-learn][]
-   [NumPy][]

[Ocaml]: http://caml.inria.fr
[Dune]: https://dune.build
[Batteries]: http://batteries.forge.ocamlcore.org
[goblint-cil]: https://github.com/goblint/cil
[Ocamlgraph]: http://ocamlgraph.lri.fr/index.en.html
[Apron]: http://apron.cri.ensmp.fr/library
[Yojson]: http://mjambon.com/yojson.html
[pyml]: https://github.com/thierry-martinez/pyml
[Ppx_compare]: https://github.com/janestreet/ppx_compare
[Ppx_deriving]: https://github.com/whitequark/ppx_deriving
[Python]: https://www.python.org
[Scikit-learn]: http://scikit-learn.org
[NumPy]: https://numpy.org
[OPAM]: http://opam.ocaml.org
[fasoo]: http://en.fasoo.com/sparrow

## How to Build
Initialize an OPAM switch, install the dependencies, and build with Dune:
```sh
$ git clone git@github.com:ropas/sparrow.git
$ cd sparrow
$ opam install . --deps-only
$ dune build
$ dune test     # run the regression tests
```

Optionally, you need to set up environment variables to use machine-learning features.
`SPARROW_BIN_PATH` must contain `harmless_unsoundness.py` and `SPARROW_DATA_PATH`
the trained classifiers. When running from the source tree:
```sh
$ export SPARROW_BIN_PATH=$PWD/bin
$ export SPARROW_DATA_PATH=$PWD/etc
$ pip install -r requirements.txt
```
If pyml cannot find the Python shared library, set `PYML_LIBRARY` to its path.

## Run the analysis
You can run Sparrow for buffer overflow detection on pre-processed C files. For example:
```sh
$ dune exec -- sparrow test.i
# partially flow-sensitive analysis with degree [0-100]
$ dune exec -- sparrow -pfs 10 test.i
# selectively unsound analysis with bugfinder level [0-2]
$ dune exec -- sparrow -bugfinder 2 test.i
```
