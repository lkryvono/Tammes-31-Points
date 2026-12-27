# Certificates

The computational part of the proof: exact data on which the Lean kernel evaluates the checkers of
[LeanCode](../LeanCode). This folder holds the data, 32,348 Lean modules in 248 compressed files,
together 9,237 MB. The files `Trees-….trees`, `CubicSteps-….tar.xz` and `MoreTrees-….tar.xz`, 6.1
GB, are too large for the repository. They are the 151 files of its release `certificates`.

## Files

| Files | What they establish | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of the grids with 32 to 96 levels and 16 to 64 parts (files `T…`), and the same numbers in the packed forms that the certificates use (files `PT…`, `BT…`, `LB…`, `CG…`, `FB…`) (Section 4) | 72 | 1.0 | `N31.T64.cov`, `N31.CG16.ok` |
| [Degrees](Degrees.tar.xz) | Weights that depend on the degrees and on the position beside a few chosen vertices: there are not two vertices of degree 3 (`Two33_0`), and a vertex of degree 3 has neighbours of large degree (files `Two…`, `Link…`); the possible words of degrees around a vertex of degree 8 (files `Hub8/…`, `Gate8`), of degree 9 (`Nine/…`, `Gate9`), around two vertices of degree 8 (`Adj/…`, `Two8/…`, `GateA`, `Gate88`) and around a neighbour of a vertex of degree 3 (`Three6/…`, `Gate3`) (Sections 5, 9 and 10) | 299 | 3.4 | `N31.words8`, `N31.words9`, `N31.wordsA`, `N31.words88`, `N31.words3` |
| [VertexStars-1](VertexStars-1.tar.xz) to [VertexStars-9](VertexStars-9.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees, and the check of the three prices for the 34 searched classes and of the classes that the prices exclude (files `StarJ/…`) (Section 6) | 1,669 | 161.8 | `N31.StarJ.rowsF`, `N31.StarJ.rowsG` |
| [Search-01](Search-01.units) to [Search-57](Search-57.units) | The stored search. Each file `L/C…` treats a part of the search of one class of degrees, each file `L/E…` a part of the search from a vertex of degree 8. Every triangulation that the search leaves is in the list of 19,124 triangulations with degrees 4 to 7, or in the list of 146 with a vertex of degree 8 (Sections 6, 7 and 9) | 17,307 | 2278.7 | `N31.search`, `N31.search8` |
| [SearchTables](SearchTables.tar.xz) | The tables of the prices for each class (files `B/C…`), the lists of the triangulations (files `B/M…`), and the modules that put the parts of the search together (`L/All`, `L/Search8`) (Sections 6 and 9) | 265 | 0.9 | `N31.search`, `N31.search8` |
| [NoFurtherPoint](NoFurtherPoint.tar.xz) | The proof that there are no 32 points at this distance: bounds for the costs of the stars and the prices for all classes of degrees of 32 points (files `None/…`) (Section 5) | 8 | 0.01 | `N31.none32` |
| [ExceptionalSearch-1](ExceptionalSearch-1.tar.xz) to [ExceptionalSearch-24](ExceptionalSearch-24.tar.xz) | The searches from a vertex of degree 9 or from one of two vertices of degree 8 (files `Oct/…`) and from a neighbour of a vertex of degree 3 (files `Oct3/…`) (Section 10) | 2,706 | 703.8 | `N31.Oct.search9`, `N31.Oct3.search` |
| [ExceptionalDegrees](ExceptionalDegrees.tar.xz) | The lists of the triangulations that these searches find, with the tests that all of them are triangulations (Section 10) | 14 | 0.01 | `N31.Oct3.left` |
| [Exclusion](Exclusion.tar.xz) | The theorems that exclude the triangulations of the two long lists, block by block, from the certificates in the other files (Sections 9 and 11) | 57 | 0.09 | `N31.outL`, `N31.outEL` |
| `Trees-0-01` to `Trees-0-81`, `Trees-1-01` to `Trees-1-26`, `Trees-S-01` to `Trees-S-23` | The certificates of the triangulations and their trees of boxes. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 9, 11 and 12) | 5,362 | 4152.6 | `N31.O0.into`, `N31.O1.out` |
| `CubicSteps-1` to `CubicSteps-9` | The certificates for the boxes near the best configuration, in which the angles of the triangles are replaced by polynomials of degree three in the inner products (files `Cu0/…`) (Section 12) | 534 | 876.3 | `N31.Cu0.dead` |
| `MoreTrees-1` to `MoreTrees-12` | The triangulations that need one certificate or a small tree of boxes, many in one file (files `KG…`, `KC…`, `KB…`), the data that several files share (files `Rows/…`), and the modules that put the parts of the two largest trees together (files `O0/J…`, `O0/Top` and `O1`) (Sections 9 and 11) | 4,049 | 1058.3 | `N31.outL` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate (`LocData`), the table of the numbers of the best configuration (`RefD`), and the last boxes of the triangulation of the best configuration (Sections 12 and 13) | 6 | 0.09 | `N31.local_unique` |

The 151 files of the release belong into this folder. The command

```sh
gh release download certificates --dir Certificates
```

of the GitHub command line program, given in the root of the repository, loads them; they can also
be loaded by hand from the page of the release. [RELEASE.sha256](RELEASE.sha256) lists their
SHA-256, and `unpack.py` compares them with this list before it reads them.

The third column gives the number of modules, the fourth the size of the files. The modules have
29,073 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode/N31](../LeanCode/N31) that import them.

## The modules

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`packed "…"`, `packedB "…"`), definitions that arrange them, and theorems
of the form `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a
checker on the data. Almost all of these modules were written by programs. Their headers often name
the program; the programs are not part of this repository, and nothing in the verification depends
on them: Lean checks the modules as they are.

## The form of the files

Most files are archives of modules (`tar.xz`). Two kinds of files have a form of their own, because
the modules contain many numbers that can be computed from the others.

The files `Search-….units` hold the modules of the search. Such a module contains the steps of the
search, the states that they lead to, the prices, and the numbers for the arguments that end the
search early. The file holds only the steps and those numbers that do not follow from them, in an
arithmetic code. `unpack.py` repeats the search and computes the rest.

The files `Trees-….trees` hold the modules of the trees of boxes. A certificate consists of the
weights, of the numbers for the edges, and of an upper bound for each face. The bound is the maximum
of a sum of entries of the tables. The file leaves out the bounds, and `unpack.py` computes them
again.

The programs are in the folder [programs](programs): `searchdata.py` and `units.c` for the search,
`treedata.py`, `bounds.c` and `rows.c` for the trees, `native.py`, which compiles the C programs,
and `zpack.c`, a part of the library zlib 1.2.11, which compresses the numbers in the modules in
exactly the same way on every computer. Nothing has to be trusted here: `unpack.py` writes a module
only if its SHA-256 is that of the manifest, and Lean checks every module.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N31](../LeanCode/N31). From the root of
the repository:

```sh
gh release download certificates --dir Certificates
python3 unpack.py
```

This writes the modules and then compares every Lean module below `LeanCode` with
[MANIFEST.sha256](MANIFEST.sha256). The manifest lists the SHA-256 of the 32,886 modules of the two
libraries, of a data module in its unpacked form. `python3 unpack.py --check` only compares the
modules, and `python3 unpack.py --clean` removes the unpacked modules again. It needs Python 3 and a
C compiler and takes more than 20 hours of processor time, which it divides among all processors of
the computer.
