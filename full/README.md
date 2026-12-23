# Lean supplement · Cyclic Gowers norms

[Paper](https://github.com/andrewgcodes/cyclic-gowers-preprint/blob/fc733a18b44d595b549d77b50ec0f9aea26522a6/Gao-Cyclic-Gowers.pdf) · [Reading guide](REVIEW.md) · [Fourth-order walkthrough](FOUR.md) · [Highlights](Highlights.tsv) · [Declaration index](Index.tsv)

For the two all-order estimates, start with [OrdersPaper.lean](proofs/cyclic-orders/OrdersPaper.lean). For the joint bound in §101, read [OrdersExactFour.lean](proofs/cyclic-orders/OrdersExactFour.lean) and the [definition of Simultaneous](proofs/cyclic-orders/OrdersArityWitness.lean#L17-L27). For the lower bound, compare [external competitors](proofs/cyclic-orders/OrdersMalcevTests.lean#L13) with [the order of the quantifiers](proofs/cyclic-orders/OrdersMalcev.lean#L11).

The original Lean files are unchanged. The reading guide uses the section numbers of the combined paper. The [higher-order reductions](Further-results.md) include conditional results. In particular, [combined_five_of_test](proofs/cyclic-orders/OrdersJointFive.lean#L97) assumes `TripleTest`.

| Project | Local modules | Selected declarations | Contents |
|---|---:|---:|---|
| [cyclic-u3](proofs/cyclic-u3/) | 81 | 14 | Direct Heisenberg product theorem and interval transfer |
| [cyclic-u4](proofs/cyclic-u4/) | 327 | 14 | Direct fourth-order proof and shared finite Gowers library |
| [cyclic-sharp](proofs/cyclic-sharp/) | 651 | 33 | Fourth-order sharp dimension, projection and obstruction |
| [cyclic-orders](proofs/cyclic-orders/) | 3,973 | 4,094 | All orders, optimality, intervals, sparse results and joint bounds through order four |

The middle columns count different objects. Each project has many declarations per module. A selection is the list of roots given to an independent checker, which also checks their dependencies. The four dependency sets overlap.

## What the combined check covered

The four projects share source dependencies. To check the whole deposit we staged their union, compared every source against its inventory, compiled the resulting 5,081 modules and replayed their complete import closure from [one entry point](verification/replay/ReviewAll.lean). A separate run of Nanoda on every distinct theorem name included the library declarations used in the proofs.

| Question | Result | Evidence |
|---|---:|---|
| How many source modules? | 5,032 project and 49 PFR | [Source inventory and per-module counts](verification/replay/audited.tsv) |
| How many distinct staged declarations? | 60,604 | [Lean inspector](verification/replay/inspect.log) |
| Which of those names are theorems? | 45,353 | [Complete theorem list](verification/replay/all-theorems/theorems.txt) |
| How many declarations did the full export check, including dependencies? | 144,824 | [Export result](verification/replay/all-theorems/result.json) |
| Which declarations have published type listings? | 4,149 theorems and 6 definitions | [Index with source locations](Index.tsv) |

These rows have different denominators. In particular, 144,824 includes library dependencies and the four published selections overlap. The index also contains three axiom signatures for each listing. The [run record](verification/replay/result.json) identifies the source revision, dependencies, tools and checksums. It records only the three standard axioms listed below. A kernel check establishes a statement in the formal definitions. Assessing its mathematical meaning still requires reading those definitions and matching the quantifiers to the paper.

Several modules generate the same declaration name. For the [six occurrences with different proof terms](verification/replay/alternate-proofs.tsv), the type and universe parameters agreed. The inspector submitted each alternate proof to the kernel under a fresh name and checked the axioms of its dependencies. Nanoda sees the merged environment and checks one proof per distinct theorem name. The three files added for the shorter article are [checked separately](#additional-proofs-for-the-dimension-manuscript).

## Following a proof through the files

The [dependency table](verification/replay/reachable.tsv) shows which highlighted declarations refer, possibly through intermediates, to weak integer PFR, rank capture, qualitative inversion and the conditional fifth-order reduction. For example, the proof of the sharp upper bound reaches both the normalized inverse theorem and the finite rank lemma. It does not use the conditional fifth-order result.

The following needs only Python 3.10 or later. Start in this directory and use the fully qualified names from [Highlights.tsv](Highlights.tsv).

    python3 dependencies.py Cyclic.Orders.optimal
    python3 dependencies.py Cyclic.Orders.optimal Cyclic.Orders.Return.table_rank
    python3 dependencies.py Cyclic.Orders.optimal Cyclic.Orders.Joint.TripleTest

The first command lists direct references. The second follows a shortest chain and prints source locations. The third checks for a path to a conditional hypothesis. The [trace](Trace.lean) uses constants referenced in both types and bodies, restricted to the project and staged PFR modules. It combines references for repeated names. Thus a positive result describes a syntactic path, without claiming that the dependency is mathematically necessary. A missing path is relative to those modules. A location may be absent for a generated declaration. Paths beginning PFR/ refer to files in the staged build directory.

To regenerate the graph from a completed build, use the same shell as in step 2 below.

    python3 dependencies.py --compare-build "$MATHLIB" "$WORK/build"

## 1. Check the deposit

Run the commands below from the directory containing this README. The first check needs Python 3.10 or later and no Lean installation.

```bash
python3 check.py
```

This checks the [file hashes](SHA256SUMS), the four original Git tree IDs, source inventory and incremental records, the four selections against their printed types, the index, the bundled PFR sources and the module graphs. It does not compile proofs. The inventories detect changes relative to this deposit. They provide no independent signature of its origin.

## 2. Compile and replay every module

Use Git, Python and [elan](https://github.com/leanprover/elan). Allow substantial time, memory and disk space. Keep the build outside the source directories. Run the following in one shell, retaining `WORK` for the next step.

```bash
export WORK="$(mktemp -d)"
export MATHLIB="$WORK/mathlib"
elan toolchain install leanprover/lean4:v4.33.1
git init "$MATHLIB"
git -C "$MATHLIB" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$MATHLIB" fetch --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$MATHLIB" checkout --detach FETCH_HEAD
(cd "$MATHLIB" && lake exe cache get)
python3 replay.py "$MATHLIB" "$WORK/build" --jobs 2
```

[replay.py](replay.py) requires a new output directory. It checks the Lean version, Mathlib revision and tracked files of the dependency checkouts used in the search path. The Mathlib cache supplies compiled dependencies. All project and PFR modules are built from source, with warnings treated as errors. Use `--jobs 1` to reduce concurrency.

- **Coverage.** The build takes the union of the four projects. It compiles 5,032 distinct local modules and 49 PFR modules. The generated `ReviewAll.lean` imports the 53 terminal modules, so their transitive imports include the entire union.
- **Axioms.** [Inspect.lean](Inspect.lean) checks that every staged module was loaded and asks Lean for the transitive axioms of each of its constants. Some theorems, especially generated equations, may occur in several modules. The inspector requires matching types. Where a proof body differs from the imported one, it rechecks that proof under a fresh name in the Lean kernel and inspects its dependencies. The build lists those occurrences in `alternate-proofs.tsv` and counts distinct names once. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. This includes modules without explicit `#print axioms` commands.
- **Kernel.** `leanchecker -v --fresh ReviewAll` replays the combined environment, including imported dependencies, in a fresh Lean kernel. This is a check by Lean itself. The driver requires a successful exit. It records hashes of the compiled files in `replayed.json` only after success. The next step rejects changed files.

The original per-project scripts remain available for comparison. Their separate builds overlap. The original all-orders driver has 579 fresh replay targets and omits some standalone modules. Its five-target description in the archived notes is incomplete.

**PFR.** The bundled archive is from [teorth/pfr at 7d6404b](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed) and contains its upstream license. [Staging](proofs/cyclic-orders/replay.py#L21-L40) removes four `:= by volume_tac` defaults from measure binders in `PFR/WeakPFR.lean`, making the measures explicit. The staged bytes are checked against [weak-pfr.txt](proofs/cyclic-u4/weak-pfr.txt).

## 3. Reproduce the four independent checks

This step additionally needs Rust with Cargo and a C toolchain. The pinned exporter defaults to Lean 4.33.0. Build it with **4.33.1** to match the proof files. Keep the checked-out revisions and their compiled binaries together.

```bash
git clone https://github.com/leanprover/lean4export.git "$WORK/lean4export"
git -C "$WORK/lean4export" checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
(cd "$WORK/lean4export" && ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4export)
git clone https://github.com/ammkrn/nanoda_lib.git "$WORK/nanoda_lib"
git -C "$WORK/nanoda_lib" checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$WORK/nanoda_lib" && cargo build --release --locked --bin nanoda_bin)
python3 nanoda.py "$MATHLIB" "$WORK/build" "$WORK/lean4export" "$WORK/nanoda_lib" "$WORK/exports"
```

[nanoda.py](nanoda.py) runs each selection in its own fresh directory. To run one selection, add an option such as `--project cyclic-u3` and give a new output path. Each directory contains the proof export (`check.ndjson`), configuration, Nanoda log, printed types and a JSON result with hashes. The driver checks the success message, compares the type listings byte for byte and checks the all-orders count and export hash against the original receipt.

Nanoda has its own type checker. This check depends on faithful export, the checker implementation and the selected definitions. The configurations permit the three axioms by name, enable the natural number and string extensions, and treat unpermitted axioms as errors. The final lines of each listing print the permitted axiom types.

## 4. Check every theorem with Nanoda

For wider coverage, run this additional check on the same compiled modules. It uses the export library at the pinned revision with [a separate entry point](ExportTheorems.lean). The entry point enumerates the distinct theorem names across all 5,081 staged modules, including internal lemmas, instead of passing a list of selected names on the command line.

```bash
python3 nanoda.py "$MATHLIB" "$WORK/build" "$WORK/lean4export" \
  "$WORK/nanoda_lib" "$WORK/full" --project all-theorems
```

The file `all-theorems/theorems.txt` in that output directory lists the roots. The driver checks that the list includes every theorem in [Index.tsv](Index.tsv). The separate Nanoda setting `pp_declars` only controls what gets printed. In this run it prints the norm identity `Cyclic.Gowers.U_pow` as a sample. Nanoda checks the entire export, including definitions used by the proofs. Unused definitions need not occur in it.

## Additional proofs for the dimension manuscript

[ReadTheorem.lean](ReadTheorem.lean) gives a way to check the quantifiers directly. It [expands the Gowers moment](ReadTheorem.lean#L23-L40), proves that the constant function one passes the threshold, proves [compactness of each layer modulo its intersection lattice](ReadTheorem.lean#L58-L80) and shows that [the orbit has distinct cosets](ReadTheorem.lean#L82-L97). The [upper bound and least exponent](ReadTheorem.lean#L100-L137) use the real part of the cube average, with the exact power of the threshold. The geometric data come from the original model.

[DirectRank.lean](DirectRank.lean) establishes the finite rank deduction from the fourth-power quadruple count on each subset of each line, with the density parameter and logarithmic dimension exponent used in the projection step. [CubeDual.lean](CubeDual.lean) verifies the implication from a finite representation as a combination of bounded cubic convolutions to the dual Gowers inequality, including [every affine pullback](CubeDual.lean#L127-L130). [The representation itself survives restriction](CubeDual.lean#L83-L108). It permits arbitrary finite abelian groups, arbitrary homomorphisms and unbounded functions against which the test is paired. The construction of a nilsequence having this representation is a separate argument in the dimension manuscript.

These three files lie outside the original source trees and historical counts. After the full replay, check them with

```bash
python3 check_direct.py "$MATHLIB" "$WORK/build" "$WORK/direct"
```

For DirectRank, the [printed type](verification/direct-rank.txt) comes from a separate Nanoda export. This result starts with the line-count hypothesis. The Fourier argument giving that hypothesis and the subsequent passage back to Haar measure are distinct steps.

## Reading the historical evidence

The [all-orders receipt](verification/receipt.json) at source revision `f11ab4f44c087c0d07c4880b345fedc7a1ec921b` reports 4,094 roots and 125,246 declarations including dependencies. This is the last export described on p. 356. The earlier counts in §101 overlap it. The [printed types](verification/checked-types.txt) omit proof bodies. [U³](verification/cyclic-u3.txt), [U⁴](verification/cyclic-u4.txt) and [sharp U⁴](verification/cyclic-sharp.txt) have separate listings. The large raw exports are regenerated locally.

[Checkpoint 495](verification/o495.sha256) is a source inventory. The logs for checkpoints 496–503 cover 16 subsequent module checks. They do not constitute a full replay transcript. The original [bindings](verification/BINDINGS.sha256) refer to the source archive's paths. The checker resolves `incremental/receipt.json` to [incremental.json](verification/incremental.json) and `source-files.sha256` to the [original manifest](verification/original-source-files.sha256). For the four revised project READMEs only, the original bytes are in [verification/readmes](verification/readmes/). [source-files.sha256](source-files.sha256) describes the present project directories.
