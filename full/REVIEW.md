# Reading the formal statements

[Paper](https://github.com/andrewgcodes/cyclic-gowers-preprint/blob/fc733a18b44d595b549d77b50ec0f9aea26522a6/Gao-Cyclic-Gowers.pdf) · [Replay instructions](README.md) · [Selected statements](Highlights.tsv) · [All four type listings](Index.tsv)

For a single file starting at the cube formula, read [ReadTheorem](ReadTheorem.lean). Its two final theorems state the sharp upper bound and its optimality. They use the original results and include explicit checks of compactness on every filtration layer and injectivity on a full period.

Start with [OrdersPaper](proofs/cyclic-orders/OrdersPaper.lean). Both conclusions fit on one page. Read the order of the quantifiers first, then the predicates governing the model. For the proof given in Lean in §101, go directly to [the fourth-order argument](#why-the-fourth-order-exponent-is-exactly-two).

## What is uniform?

Write $L=\log_2(2/\delta)$. In both cyclic theorems the constant $C$ is chosen after the order $s$ and before $N$, $\delta$ and $f$. The notation `[NeZero N]` excludes zero and allows $N=1$ and composite $N$. The exponent $s-2$ uses natural subtraction with the hypothesis $2\le s$.

- [Theorem 1.1](proofs/cyclic-orders/OrdersPaper.lean#L11-L25) gives dimension at most $C L^C$. The Lean variable `L` **inside the statement** denotes the nonnegative Lipschitz bound. The inequality at every point is $|F(x)|+\mathrm{Lip}\le 1$, with the same bound for both metrics.
- [Theorem 17.1(1)](proofs/cyclic-orders/OrdersAll.lean#L51-L63) gives dimension at most $C L^{s-2}$. The function $B$ is chosen with $C$. Thus the Lipschitz bound $B(\delta)$ is uniform in $N$ and $f$, with no stated growth rate. See [optimal_paper](proofs/cyclic-orders/OrdersPaper.lean#L27) for the conventions of §2.
- [The joint claim](proofs/cyclic-orders/OrdersArityWitness.lean#L17-L47) places the dimension bound and normalization under one existential quantifier for the model, orbit and readout. Its proof [splits into orders two, three and four](proofs/cyclic-orders/OrdersArityThrough.lean#L29-L45). The remaining test condition would require $2\le j$ and $j+3\le4$, which is impossible.

All three give correlation at least $(\delta/2)^C$. Dividing a test in the second result by $1+B(\delta)$ could lose polynomial correlation. This is why the third assertion needs a separate argument.

## Definitions worth expanding

| Question | Source and interpretation |
|---|---|
| Which uniformity norm? | [GowersDefs](proofs/cyclic-u4/GowersDefs.lean#L21-L34) uses normalized finite expectations and conjugates odd subsets of the directions. [mixed_sq and U_pow](proofs/cyclic-u4/GowersCore.lean#L150-L168) identify the diagonal cube average with a nonnegative quantity. The outer norm therefore agrees with the paper. [U_one_bound](proofs/cyclic-u4/GowersCS.lean#L213) implies $\delta\le1$. |
| What is a model of dimension $d$? | [Model](proofs/cyclic-orders/OrdersModelBase.lean#L12-L22) gives an ordered law on $\mathbb R^d$ with positive sorted weights. [Realized](proofs/cyclic-orders/OrdersCoordRealize.lean#L200-L223) records the Lie group, its Lie algebra dimension, simple connectivity, discrete lattice, compact quotient, filtration and heights. The nilpotency class is **at most** the filtration length. |
| Which arithmetic heights? | [PaperPresentation](proofs/cyclic-orders/OrdersPaperBounds.lean#L26-L41) requires both Lie bracket coefficients and time-one commutator coordinates to lie in $\{-1,0,1\}$. The [bracket calculation](proofs/cyclic-orders/OrdersCoordBracket.lean) uses the Lie algebra of the group. |
| Which distances? | [Paper.chain and Paper.word](proofs/cyclic-orders/OrdersPaperMetrics.lean#L13-L30) use the cheaper orientation per step in the coordinate chain and absolute generator times in a word. [PaperLipschitz](proofs/cyclic-orders/OrdersPaperBounds.lean#L55) requires both inequalities. |
| What has least period $N$? | The orbit $a^n\Gamma$. The conclusions require $a^N\in\Gamma$ and exclude every positive smaller return. A scalar readout can repeat sooner. [The clock construction](proofs/cyclic-orders/OrdersApexPeriod.lean) upgrades a period to the least period. |

**Conventions.** [OrdersAll](proofs/cyclic-orders/OrdersAll.lean) pairs $f$ with the conjugate of $F$ and uses $xyx^{-1}y^{-1}$. In §2 the commutator is $x^{-1}y^{-1}xy$. The [signed basis](proofs/cyclic-orders/OrdersPaperBasis.lean) replaces every basis vector by its negative. Applying the second convention to $x^{-1},y^{-1}$ gives the original commutator, now with negated coordinates. Both heights and distances are preserved. Conjugating the readout gives the product pairing of Theorem 1.1.

## How the two all-order proofs connect

1. [Common faces](proofs/cyclic-orders/OrdersMomentsCommonFaces.lean) supplies the induction step used in [OrdersAll](proofs/cyclic-orders/OrdersAll.lean#L17-L37). [Sparse real agreement](proofs/cyclic-orders/OrdersSparseReal.lean) produces a nil-polynomial agreeing with the labels on a large set. Its prime specialization supplies the input to [inversion](proofs/cyclic-orders/OrdersFibreFromAgreement.lean).
2. [OrdersAgreement](proofs/cyclic-orders/OrdersAgreement.lean#L12-L25) separates order two, passes from primes to arbitrary cyclic groups and invokes [normalization](proofs/cyclic-orders/OrdersNormalize.lean). There is no remaining agreement hypothesis in [all_orders](proofs/cyclic-orders/OrdersAll.lean#L36).
3. The normalized theorem supplies a [finite list of models and tests](proofs/cyclic-orders/OrdersApexQualitative.lean) at a fixed threshold. The sharp proof uses this qualitative information. [Sparse rank](proofs/cyclic-orders/OrdersReturn.lean#L59-L70) and [Haar projection](proofs/cyclic-orders/OrdersProjection.lean#L12-L32) control the dimension after compression. The projection conclusion bounds the squared norm of a conditional expectation on the quotient. [SharpDimension](proofs/cyclic-orders/OrdersApexFinish.lean#L18) collects the upper and lower statements.

The printed §24 invokes Candela–Szegedy regularity. The formal proof instead uses the normalized theorem, the finite list and an [energy increment](proofs/cyclic-orders/OrdersBlocksBridge.lean). This is a difference in proof, even though the cyclic conclusions agree. The formal Haar projection theorem quantifies over ordered coordinate models. Applying it to an abstract nilmanifold also requires a choice of adapted coordinates.

## Why the fourth-order exponent is exactly two

See the [detailed fourth-order walkthrough](FOUR.md) for the intermediate estimates. [OrdersExactFour](proofs/cyclic-orders/OrdersExactFour.lean#L16-L59) is the entry point for §101. Its short proof of `dyadic_square` uses [square_of_skew](proofs/cyclic-orders/OrdersExactFourCore.lean#L13) and the [skew estimate](proofs/cyclic-orders/OrdersMomentsExactFour.lean). The following steps explain the two integers in [Dyadic 8 16](proofs/cyclic-orders/OrdersNearFourBlockDefs.lean#L39).

1. Set $n=t^8$. On sufficiently large primes the [measured frequency statement](proofs/cyclic-orders/OrdersGowersExactFourGoal.lean#L12-L18) bounds the auxiliary count by $Ct^{10}$. The [cubic construction](proofs/cyclic-orders/OrdersLayersExactFourGoal.lean#L13-L20) produces a common kernel on at most $Ct^{12}$ directions.
2. [Spectral return](proofs/cyclic-orders/OrdersNetworkExactFourReturn.lean) removes a shifted cubic factor while retaining Fourier mass in a box on those directions. The [relative quadratic argument](proofs/cyclic-orders/OrdersApexExactFourRelative.lean) can use the whole box because $t^{12}\le n^2$.
3. [real_four](proofs/cyclic-orders/OrdersExactFourJoin.lean#L17-L80) multiplies the two factors. Their dimension costs add to $O(n^2)$ and the logarithmic regularity cost stays $O(n)$. The [dyadic transfer](proofs/cyclic-orders/OrdersNearFourDyadic.lean) handles the passage to general inputs and periods.
4. [Rounding](proofs/cyclic-orders/OrdersUnitsExactFourParameter.lean#L14-L79) chooses the least integer $t$ whose eighth power reaches the required bit count. The overshoot factor is at most $2^8$. Hence $t^{16}=O(L^2)$ and $2^{-O(t^8)}$ gives polynomial correlation. There is no limit in $\varepsilon$. [Optimality](proofs/cyclic-orders/OrdersExactFourExponent.lean#L12-L40) follows by relaxing the normalized competitor class.

The statement [combined_five_of_test](proofs/cyclic-orders/OrdersJointFive.lean#L97) assumes [TripleTest](proofs/cyclic-orders/OrdersJointFive.lean#L23-L29). The [additional reductions](Further-results.md) do not settle the general joint problem.

## What the lower bound rules out

For Corollary 17.2 start with [Malcev.Attainable and minimum](proofs/cyclic-orders/OrdersMalcev.lean#L11-L44). Fix the order and a candidate exponent. The dimension multiplier must be uniform in the threshold. At each $\delta$ the competitor may choose the degree, arithmetic height, Lipschitz budget and *any positive* correlation threshold. These choices precede the modulus and the signal.

| Class | Definition | Least exponent |
|---|---|---|
| Linear tests with $N$ a period | [Budget](proofs/cyclic-orders/OrdersApexOptimal.lean#L15-L30) | [minimum_exponent](proofs/cyclic-orders/OrdersAll.lean#L64) |
| Integer polynomial segments on the representatives, with no periodicity requirement | [CurveBudget](proofs/cyclic-orders/OrdersApexCurve.lean#L15-L25) | [minimum_segment_exponent](proofs/cyclic-orders/OrdersAll.lean#L68) |
| External presentations, including periodic quotient morphisms | [External](proofs/cyclic-orders/OrdersMalcevTests.lean#L13-L25) | [Nil.Malcev.minimum](proofs/cyclic-orders/OrdersMalcev.lean#L41) |

The [external frame](proofs/cyclic-orders/OrdersMalcevDefs.lean#L13-L28) assumes an adapted ordered chart, a lattice given by the integer points and continuity of multiplication in coordinates. [Frame.law](proofs/cyclic-orders/OrdersMalcevLaw.lean) derives the weighted polynomial law. [traditional_lower](proofs/cyclic-orders/OrdersMalcevTraditional.lean#L12-L32) spells out the comparison with a smooth chart and the actual Lie bracket.

**Why primes suffice.** For $m=s-2\ge 1$ the [formal family](proofs/cyclic-orders/OrdersLowerExact.lean#L12-L23) has norm at least $4^{-mr}$ and forces dimension at least $mr+(r+1)^m$ for detection on sufficiently large primes. There are [one direction per variable and one coefficient for each choice of at most one variable from each of $m$ blocks of $r$ variables](proofs/cyclic-orders/OrdersDenomLowerDefs.lean#L16-L18). Take $\delta=4^{-mr}$, so $L=1+2mr$. For any exponent $e<m$ and fixed multiplier, choose $r$ so the proposed dimension is too small. Then fix the competitor budgets at this $\delta$, take the error smaller than its correlation threshold and choose a sufficiently large prime. This contradicts a guarantee for every modulus. [Order two](proofs/cyclic-orders/OrdersApexTwo.lean) is separate.

This proves the exponent via a different family from Theorem 14.1. The written theorem treats all sufficiently large moduli. The standalone [fourth-order obstruction](proofs/cyclic-sharp/SharpLower.lean#L13-L23) gives the threshold $10+\binom{12}{2}=76$ at $r=10$ for degree-at-most-three competitors on large primes. It does not establish all the assertions about the example on p. 1.

## Intervals and the direct proofs

The [relative interval norm](proofs/cyclic-u4/IntervalU4Defs.lean#L13-L17) uses the representatives $0,\ldots,N-1$, zero extension to the group of order $8N$, and division by the norm of the extended indicator. The [all-order interval estimates](proofs/cyclic-orders/OrdersIntervals.lean#L13-L60) and the [normalized fourth-order estimate](proofs/cyclic-orders/OrdersExactFour.lean#L44-L54) restrict an ambient orbit of least period $8N$. The [comparison of attainable exponents](proofs/cyclic-orders/OrdersIntervals.lean#L225-L266) concerns polynomial segments. The discussion on p. 10 of other origins and ambient moduli uses a written argument.

The standalone projects retain their original theorem numbers. In particular, two declarations end in `theorem_1_1`.

| Combined paper | Standalone result | What it supplies |
|---|---|---|
| Theorem 40.1 and §46.3 | [Cyclic.U3.theorem_1_1 and interval](proofs/cyclic-u3/U3Theorem11.lean#L31-L61) | $O(L)$ standard three-dimensional Heisenberg factors, one normalized readout for the [simultaneous chain metric](proofs/cyclic-u3/U3CoordQuotient.lean#L117). Both statements give $N$ as a period. The [common model](proofs/cyclic-orders/OrdersThreeCombined.lean#L18-L37) adds a clock for least period in the cyclic statement. |
| Theorem 48.1 | [Cyclic.theorem_1_1](proofs/cyclic-u4/Theorem11.lean#L25-L37) | A normalized fourth-order test of polylogarithmic dimension, with heights at most two and $N$ a period. |
| Fourth-order sharp dimension | [Cyclic.Sharp.cyclic_four](proofs/cyclic-sharp/SharpDirect.lean#L20-L29) | Dimension $O(L^2)$ with threshold-dependent Lipschitz bound, heights at most two and $N$ a period. |

For the weak integer PFR input see the [sumset-to-difference conversion](proofs/cyclic-u3/U3DenomWeak.lean#L14). Squaring the doubling parameter changes the size and rank constants from 17 and 40 to 34 and 80. This input is distinct from the convex PFR conjecture in §§74–78.

## Sparse results and verification scope

- [Theorem 25.1](proofs/cyclic-orders/OrdersReturn.lean#L59-L70) chooses the subset before the rational vector space, label and error subspace. Extending the label arbitrarily outside the original set is harmless because the selected cubes are internal. Changing the alternating sum by an overall sign preserves membership in a subspace.
- [Theorem 25.2](proofs/cyclic-orders/OrdersCoefficientsCompanionOn.lean#L12-L27) uses labels on the actual subset and retains anchors in the selected set with a common denominator. [Theorem 25.3](proofs/cyclic-orders/OrdersDenomCompanion.lean#L34-L55) gives the metric conclusion with polynomial generator count. [Theorem 25.4](proofs/cyclic-orders/OrdersLowerCompanionPaper.lean#L10-L19) uses the [vector and scalar predicates](proofs/cyclic-orders/OrdersLowerCompanionOn.lean#L14-L35).
- Page 355 describes earlier snapshots. The later selection also includes [sparse_moduli](proofs/cyclic-orders/OrdersNearFourModuli.lean#L13-L22) for every cyclic power, by a [transfer through a larger prime](proofs/cyclic-orders/OrdersLowerNearFourAllModuli.lean). The route differs from the printed extension to all primes.

**A detail on p. 134.** For the characteristic-zero consequence of Theorem 25.1, first project to $V/E$ and then restrict scalars to $\mathbb Q$. The alternating sums now vanish. A rational spanning set for the projected labels also spans them over the original field. Lifting its generators and adjoining a basis for $E$ gives the stated bound. Restricting scalars on $E$ itself could make its dimension infinite.

The type listings are pretty-printed, with proof bodies omitted. Follow the source links for the definitions and full arguments. A checker establishes a formal statement with its particular hypotheses. Matching a statement to the paper, and checking the paper's other arguments, remain mathematical questions.
