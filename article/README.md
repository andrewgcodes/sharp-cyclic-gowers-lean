# Sharp dimension bounds for cyclic Gowers norms

**Andrew Kean Gao · Stanford University**

This is the Lean supplement to the dimension paper. Start with [ReviewAll.lean](ReviewAll.lean). It imports the results, displays the main signatures and asks for the axioms used. The form of the Gowers norm is in [GowersDefs](src/GowersDefs.lean#L21-L34), its cube identity in [GowersCore](src/GowersCore.lean#L150-L168), and its upper bound for 1-bounded inputs in [GowersCS](src/GowersCS.lean#L213).

## The statements in one file

[ReadTheorem.lean](src/ReadTheorem.lean) starts from the [expanded cube average](src/ReadTheorem.lean#L23-L39), including conjugation at odd vertices. It proves the exact threshold equivalence and evaluates the average on the constant function one. The [upper bound](src/ReadTheorem.lean#L100-L118) includes a proof that each filtration layer has compact quotient by its intersection lattice and the orbit visits distinct points on a full period. The [least exponent](src/ReadTheorem.lean#L122-L137) uses the same cube formula and the external competitor class. These are consequences of the main results, with the additional [compactness](src/ReadTheorem.lean#L58-L80) and [injectivity](src/ReadTheorem.lean#L82-L97) arguments given here.

## Where the results are

The [declaration index](Declarations.tsv) gives source paths and line numbers for the declarations for which Lean provides locations. Unless otherwise indicated, names below are relative to `Cyclic.Orders`.

| Paper | Lean | What to expand |
|---|---|---|
| Theorem 1.1 | [optimal](src/OrdersAll.lean#L51-L63) | [Model](src/OrdersModelBase.lean#L12-L22), [Realized](src/OrdersCoordRealize.lean#L200-L223), [least period](src/OrdersApexPeriod.lean) |
| Corollary 1.2 | [Nil.Malcev.minimum](src/OrdersMalcev.lean#L41) | [Attainable](src/OrdersMalcev.lean#L11-L16), [External](src/OrdersMalcevTests.lean#L13-L25), [Frame](src/OrdersMalcevDefs.lean#L13-L28) |
| External lower bound | [Nil.Malcev.traditional_lower](src/OrdersMalcevTraditional.lean#L12-L32) | Smooth chart, either height convention, polynomial segments or periodic quotient morphisms |
| Theorem 1.3, finite implication | [CubeBall.affine_bound](src/CubeDual.lean#L127-L130) in Cyclic.Gowers | [CubeBall](src/CubeDual.lean#L21-L28) assumes a finite representation by bounded cubic convolutions. The homomorphism may have any image. |
| Theorems 1.4 and 9.2 | [sharp_projection](src/OrdersProjection.lean#L12-L32) | For ordered models, including the layer bounds, joint tensor cost and conditional expectation |
| Theorem 1.5 | [torus_product_sharp](src/OrdersApexSharp.lean#L23) | Fourier mass on a rational subspace, with an arbitrary finite abelian factor |
| Proposition 1.7, special case | [Return.table_rank](src/OrdersReturn.lean#L17) | [Rich, Lines and RankAt](src/OrdersReturnLines.lean) use a common finite group, dyadic thresholds and rational vector spaces |
| Proposition 7.2, Step 3 | [Return.rank_of_spectral_lines](src/DirectRank.lean) | From the fourth-power line counts and density at least η/4 to rank at most C log₂(2/η)^J on a set of density at least (η/2)^C |

The [dual bound](src/CubeDual.lean) applies to arbitrary complex inputs on the source group, without a supremum bound. [CubeBall.affine](src/CubeDual.lean#L83-L108) proves that the representation survives affine pullback. The Lean hypothesis allows complex linear combinations with total absolute coefficient at most one. In §10.9 the displayed convex combinations satisfy this hypothesis. **Existence of the strengthened witness is proved in the article.** The check in this file does not verify the construction in Proposition 10.12, the analytic transfer in Lemma 10.13 or the approximation statement in Corollary 10.14.

The rank step uses a single group on each axis, exactly as on the grid in §7. For a frequency lattice use its rationalization. The lemma assumes the quadruple inequality on every subset of each line. The analytic proof that supplies those inequalities and the return to Haar measure are separate.

## Boundaries of the comparison

- In the upper bound the exponent constant and the function of the threshold are fixed before the period and signal. The **orbit** has least period N. The scalar sequence may repeat sooner. [OrdersPaper](src/OrdersPaper.lean) also supplies the signed basis and unconjugated convention of the longer preprint.
- The proof of the sharp upper bound in Lean gets its qualitative input from normalization and a [finite list](src/OrdersApexQualitative.lean). Lean uses an [energy increment](src/OrdersBlocksIterate.lean) and a [finite construction](src/OrdersBlocksBridge.lean). The article uses the qualitative interval inverse theorem and a limiting energy argument in §10. The two proofs share the strategy. The supplement does not verify the subsequence argument line by line. The argument on the grid in §7 goes directly to rank capture. The earlier Lean development passes through exact cubes. The new `DirectRank` lemma verifies the finite deduction separately.
- The [formal lower family](src/OrdersLowerExact.lean#L12-L23) for order m+2 uses the threshold 4^(−mr), dimension mr+(r+1)^m and decorrelation on sufficiently large primes. This suffices for the exponent. It does not certify the particular family or the all-moduli limit in Theorem 2.1.
- Propositions 18.1–18.3 and Theorem 18.4 are proved in the article. The rational subquotient criterion, the layer obstruction, the all-order torus example and the inverse theorem entropy bound are outside the formalization.
- The statements involve connected, simply connected groups with the specified filtrations, marked bases and metrics. A formal proof does not identify a definition with an informal convention by itself.

## Reproduce

Python 3.10+, Git, elan and an ordinary C toolchain are needed for the source build. The first command checks hashes, imports and coverage only. Run from this folder.

```bash
python3 review.py
export WORK="$(mktemp -d)"
export MATHLIB="$WORK/mathlib"
elan toolchain install leanprover/lean4:v4.33.1
git init "$MATHLIB"
git -C "$MATHLIB" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$MATHLIB" fetch --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C "$MATHLIB" checkout --detach FETCH_HEAD
(cd "$MATHLIB" && lake exe cache get)
python3 review.py "$MATHLIB" "$WORK/build" --jobs 2
```

The output path must be new. Use one job to lower peak concurrency. Allow several hours for compilation and replay. [review.py](review.py) builds the 1,976 source modules and the entry point with warnings as errors. [Inspect.lean](Inspect.lean) checks that the modules loaded, compares repeated declarations and checks the transitive axiom set of every distinct constant from these modules. When different proofs of the same theorem are present, the inspector checks each alternate proof under a fresh name and inspects its dependencies. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay with Lean's `leanchecker` includes imported dependencies. The build writes signatures and axiom reports in `ReviewAll.log` and locations in `declarations.tsv`.

### Independent proof-term check

Continue in the same shell. This step also needs Rust and Cargo. The exporter must be built with Lean 4.33.1 even though its own toolchain file defaults to 4.33.0.

```bash
git clone https://github.com/leanprover/lean4export.git "$WORK/lean4export"
git -C "$WORK/lean4export" checkout --detach 15f6055e299ad5b89345e533cc2192f4cc00f659
(cd "$WORK/lean4export" && ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lake build lean4export)
git clone https://github.com/ammkrn/nanoda_lib.git "$WORK/nanoda_lib"
git -C "$WORK/nanoda_lib" checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$WORK/nanoda_lib" && cargo build --release --locked --bin nanoda_bin)
python3 review.py "$MATHLIB" "$WORK/build" --export "$WORK/lean4export" "$WORK/nanoda_lib"
```

This exports the 23 named roots (three definitions and twenty theorems) in [nanoda.json](nanoda.json) and their dependencies, including proof terms, to `$WORK/build/export/check.ndjson`. Nanoda uses its own type checker. It trusts the export format, the permitted axioms by name and its natural number and string extensions. The pretty-printed types omit proof bodies. The raw export can be regenerated with these commands.

## Reference check

The [record](verification/result.json) summarizes the run on Apple silicon. The project and PFR modules were compiled from the same staged source bytes in the larger repository audit. The three additional modules and entry point were compiled in the extracted subset. The fresh kernel replay used only this subset and the pinned external libraries. The [inspector](Inspect.lean) found 32,284 distinct constants, including 24,790 theorems, in the 1,976 modules. For [6 occurrences](verification/alternate-proofs.tsv) where an imported theorem has a different proof body, it checked the alternate term under a fresh name in the kernel and inspected its dependencies.

[Lean output](verification/ReviewAll.log) · [Kernel log](verification/ReviewAll.fresh) · [Nanoda output](verification/nanoda.log) · [Types](verification/checked-types.txt)

Nanoda checked 85,822 declarations in the closure of the 23 roots. This count includes library dependencies. It is a different population from the module inventory above. The result file records the system and hashes for traceability. A comparison with these local records can detect differences. It does not authenticate the publisher.

## Source provenance

[Sources.tsv](Sources.tsv) maps every source to its origin and hash. The 1,924 project modules are unchanged from [the public deposit](https://github.com/andrewgcodes/cyclic-gowers-preprint/tree/fc733a18b44d595b549d77b50ec0f9aea26522a6/Gao-Cyclic-Gowers-Lean). `CubeDual.lean`, `DirectRank.lean`, and `ReadTheorem.lean` are additional. The 49 PFR files in `src/PFR` are unchanged from [teorth/pfr](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed), under the [upstream license](PFR-LICENSE). In the build copy only, the script removes four `:= by volume_tac` defaults from measure binders in `PFR/WeakPFR.lean`. The measures are supplied explicitly. It checks the adapted file against the same hash as in the public deposit. No private repository or precompiled project files are required.
