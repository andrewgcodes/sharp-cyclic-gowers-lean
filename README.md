# Sharp dimension bounds for cyclic Gowers norms

**Andrew Kean Gao · Stanford University** · Lean 4 supplement

For every fixed order $s\ge 2$ and every period $N$, the optimal power of $\log_2(2/\delta)$ in the dimension of a cyclic inverse test is $s-2$. A single logarithm suffices for $U^3$. For $U^4$ the logarithm must be squared. The [upper bound](article/src/ReadTheorem.lean#L100-L118) gives polynomial correlation, unit arithmetic heights and a linear orbit of least period $N$. The [optimality statement](article/src/ReadTheorem.lean#L122-L137) allows polynomial competitors with budgets fixed before the modulus and the input.

[Download the article supplement](Gao-Lean-supplement.zip?raw=true) · [Read the main statements](article/src/ReadTheorem.lean) · [Inspect the axioms](article/verification/ReviewAll.log) · [Full development](full/README.md)

## Guide for referees

Start with [ReviewAll.lean](article/ReviewAll.lean). It collects the statements, definitions and axiom queries for the dimension paper. The table uses the numbering in *Sharp dimension bounds for cyclic Gowers norms*.

| Paper | Lean statement | Scope |
|---|---|---|
| Theorem 1.1 | [sharp_dimension](article/src/ReadTheorem.lean#L100-L118) · [optimal](article/src/OrdersAll.lean#L51-L63) | The cube threshold, the dimension bound and the least period of the orbit |
| Corollary 1.2 | [sharp_exponent](article/src/ReadTheorem.lean#L122-L137) · [minimum](article/src/OrdersMalcev.lean#L41) | The least exponent, using a different lower-bound family on large primes |
| Theorem 1.3 | [CubeBall.affine_bound](article/src/CubeDual.lean#L127-L130) | The dual inequality under affine pullbacks, assuming [a cubic convolution representation](article/src/CubeDual.lean#L21-L28) |
| Theorems 1.4 and 9.2 | [sharp_projection](article/src/OrdersProjection.lean#L12-L32) | Haar projection, filtration layers and tensor cost for ordered models |
| Proposition 1.7 and Step 3 of Proposition 7.2 | [table_rank](article/src/OrdersReturn.lean#L17) · [rank_of_spectral_lines](article/src/DirectRank.lean#L16) | The finite deduction on a common grid with rational labels, starting from the line estimate |
| Input to Corollary C.2 | [Simultaneous](full/proofs/cyclic-orders/OrdersArityWitness.lean#L17-L27) · [simultaneous_small](full/proofs/cyclic-orders/OrdersArityWitness.lean#L46) | Sharp dimension and normalized Lipschitz control together for $2\le s\le4$ |

The written proofs supply the particular example in Theorem 2.1, the limiting argument in §10, the construction of the witness for Theorem 1.3, the results of §18 and the description bounds in Appendices A–C. In particular, Corollary C.2 applies a new coding argument to the already formalized normalized estimate. The [article guide](article/README.md#boundaries-of-the-comparison) explains where the mathematical and formal proofs differ.

## Two ways to read the sources

- [article/](article/README.md) is the unpacked supplement cited in the dimension paper. It contains the selected modules and their source dependencies, including the three additional proofs [ReadTheorem](article/src/ReadTheorem.lean), [DirectRank](article/src/DirectRank.lean) and [CubeDual](article/src/CubeDual.lean). The ZIP above contains exactly these files.
- [full/](full/README.md) contains the four projects from the [longer preprint](https://github.com/andrewgcodes/cyclic-gowers-preprint/tree/fc733a18b44d595b549d77b50ec0f9aea26522a6), the additional proofs, and the combined replay tools. Section numbers in the [full reading guide](full/REVIEW.md) refer to that preprint. See the [fourth-order proof](full/FOUR.md) and [declaration index](full/Index.tsv).

The collections overlap. The [source map](article/Sources.tsv) identifies the origin and checksum of each article module. Use a local checkout to browse directories that exceed GitHub’s file display limit.

## Verification

Run the following from the repository root with Python 3.10 or later. These checks validate source inventories, imports, hashes and recorded results.

```bash
python3 -B article/review.py
python3 -B full/check.py
```

For a fresh compilation and kernel replay, follow either the [article instructions](article/README.md) or the [full instructions](full/README.md) from the corresponding directory. Both pin Lean 4.33.1 and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Recorded check | Coverage | Evidence |
|---|---|---|
| Article | 1,976 source modules, 23 selected roots, 85,822 declarations including dependencies in the independent check | [Lean run](article/verification/result.json) · [Nanoda output](article/verification/nanoda.log) |
| Full development | 5,032 project modules and 49 PFR modules, 45,353 distinct theorem names, 144,824 declarations including dependencies in the independent check | [Replay](full/verification/replay/result.json) · [Theorem list](full/verification/replay/all-theorems/theorems.txt) · [Nanoda output](full/verification/replay/all-theorems/nanoda.log) |

The full development records [separate checks of the three article proofs](full/verification/replay/additional/). The article build includes them in its own import closure.

## Attribution

Andrew Kean Gao is the author of the paper. AI systems contributed to the mathematical arguments, formalization, drafting and verification. The paper gives a section-by-section disclosure. The [PFR collaboration](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed) developed the formalization of weak polynomial Freiman–Ruzsa over the integers. Its sources retain the [upstream license](article/PFR-LICENSE).

## Citation

```bibtex
@misc{gao2026sharpcycliclean,
  author = {Gao, Andrew Kean},
  title = {Sharp dimension bounds for cyclic {Gowers} norms: {Lean} supplement},
  year = {2026},
  url = {https://github.com/andrewgcodes/sharp-cyclic-gowers-lean}
}
```

[link](https://andrew.md/papers/sharp-cyclic-gowers)
