# Cyclic inverse theorems in every order

Import [OrdersAll](OrdersAll.lean) and open `Cyclic.Orders`. Fix an integer $s\ge 2$. For every $N\ge 1$, take a function $f:\mathbb Z/N\mathbb Z\to\mathbb C$ with $|f|\le 1$ and [normalized Gowers norm](../cyclic-u4/GowersDefs.lean) $\|f\|_{U^s}\ge\delta>0$. Write $t=\log_2(2/\delta)$.

Both conclusions give a linear nilsequence $F(a^x\Gamma)$ with

$$
\left|\mathbb E_x f(x)\overline{F(a^x\Gamma)}\right|\ge(\delta/2)^{C_s}.
$$

| Lean theorem | Dimension $d$ | Bound for the readout |
| --- | --- | --- |
| `normalized` | $d\le C_s t^{C_s}$ | $\|F\|_\infty + L\le 1$ |
| `optimal` | $d\le C_s t^{s-2}$ | $\|F\|_\infty\le 1$ and $L\le B_s(\delta)$ |

Each constant $C_s$ depends only on $s$ and can differ between the rows. Each $B_s(\delta)$ is finite and independent of $N$ and $f$. In each row the same $L$ controls both the quotient and word Lipschitz seminorms. The two rows may use different witnesses. The theorem `all_orders` proves both statements. At order four the [joint theorem](OrdersExactFour.lean) gives both guarantees for one witness.

In both cases the [model](OrdersCoordRealize.lean) is a connected, simply connected nilpotent Lie group with a discrete cocompact lattice. Its filtration has length $s-1$ and its nilpotency class is at most $s-1$. The Lie structure constants and the ordered group presentation both have height at most one. The **orbit** has least period $N$ since $a^N\in\Gamma$ and $a^i\notin\Gamma$ for $0<i<N$. The scalar sequence can have a shorter period.

## One optimal normalized witness at order four

Import [OrdersExactFour](OrdersExactFour.lean). The theorem `Cyclic.Orders.normalized_square` gives a **single** step-three model, orbit and readout satisfying

$$
d\le C\log_2(2/\delta)^2,\qquad \|F\|_\infty+L\le1,\qquad
\left|\mathbb E_x f(x)\overline{F(a^x\Gamma)}\right|\ge(\delta/2)^C.
$$

Both height bounds are one. The orbit has least period $N$ for every $N\ge1$, and $L$ controls both quotient metrics. The theorem `minimum_normalized_exponent` proves that two is the least real exponent with these requirements. The declaration `normalized_square_paper` gives the product pairing with the signed basis. The interval statement `normalized_square_interval` uses the restriction of an orbit of least period $8N$.

The [frequency representation](OrdersNearFourPairs.lean) is used at a single fixed scale. [Arithmetic refinement](OrdersDenomExactFour.lean) bounds the number of fractional coordinates while retaining the integer errors separately. The [measured frequencies](OrdersGowersExactFourMeasured.lean) then give [guarded cubic phases](OrdersLayersExactFour.lean). The [Fourier estimate](OrdersNetworkExactFourReturn.lean) retains the original progression of frequencies. A [local symmetry estimate](OrdersMomentsExactFour.lean) and [quadratic integration](OrdersPartnersExactFourIntegrate.lean) recover a quadratic factor. The [joint argument](OrdersExactFourJoin.lean) combines both factors before the final normalization. No limit in $\varepsilon$ is used.

## What is optimal

`minimum_exponent` proves that $s-2$ is the least real dimension exponent for [periodic linear tests](OrdersApexOptimal.lean), even allowing an arbitrary positive correlation threshold and a finite Lipschitz bound at each $\delta$. The theorem `minimum_segment_exponent` gives the same minimum for [integer polynomial segments](OrdersApexCurve.lean). The competitor can choose a degree bound, either arithmetic height bound, either metric bound and a positive correlation threshold after seeing $\delta$, before seeing $N$ or $f$.

For $s=m+2\ge 3$ each function in the [lower-bound family](OrdersLowerExact.lean) has absolute value one and $U^s$ norm at least $4^{-mr}$ for each integer $r\ge1$. On sufficiently large primes, tests of dimension below $mr+(r+1)^m$ have uniformly small correlation for each fixed choice of competitor bounds. This covers both integer segments and periodic polynomial orbits. [Order two](OrdersApexTwo.lean) has exponent zero.

## How the proof fits together

1. [Common faces](OrdersMomentsCommonFaces.lean) supplies the positive-depth step in the [common-list induction](OrdersCommonInduct.lean). The induction uses [propagation](OrdersShortAgreement.lean) and [descent from covers](OrdersApexDescend.lean). It makes no appeal to sparse real agreement.
2. [Sparse real agreement](OrdersSparseReal.lean) runs a separate induction on the number of directions. For fixed positive $k,a,b$, it works on $(\mathbb Z/p^a\mathbb Z)^b$ for all sufficiently large primes depending on the density. If the density of exact $k$-cubes is at least $2^{-n}$ with $n\ge2$, the real label agrees on a subset of ambient density at least $2^{-Cn}$ with a [nilpolynomial](OrdersAgreementDefs.lean) of degree at most $k-1$ and bit budget $n^C$. The real coefficients of its final polynomial are unrestricted.
3. The [forward induction](OrdersForwardChain.lean) can increase the prime-power exponent. It uses [sparse filling](OrdersDenomFilling.lean), [metric moments](OrdersDenomMetric.lean) and the [carry identity](OrdersApexCarry.lean). The [reverse induction](OrdersNetworkReverse.lean) uses the [coefficient-height theorem](OrdersCoefficients.lean) on the final cover. A [translated section](OrdersFibreSection.lean) then returns the agreement set to the original domain.
4. The [prime specialization](OrdersLowerAgreement.lean) supplies real agreement in rank $s-2$ for $s\ge3$. [Prime inversion](OrdersFibreFromAgreement.lean), [suspension](OrdersControlQuant.lean) and [normalization](OrdersNormalize.lean) give the [normalized estimate](OrdersAgreement.lean). [Finite approximation](OrdersApexQualitative.lean) now supplies qualitative prime inversion, so the [sharp transfer](OrdersSharp.lean) applies. The final theorems have no residual agreement or regularity hypothesis.

## Rank and projection results

[OrdersReturn](OrdersReturn.lean) proves a simultaneous sparse rank bound on every finite abelian group. For $k\ge1$ and $K\ge2$, a family of affine $k$-cubes of density at least $1/K$ determines a subset of ambient density at least $K^{-C_k}$. For all rational vector space labels whose alternating sums on these cubes lie in a fixed finite-dimensional subspace $D$, the labels on this subset span dimension at most $C_k\log_2(2K)^{k-1}+\dim D$. The subset is chosen before the target space, labels and error subspace.

[OrdersProjection](OrdersProjection.lean) proves sharp Haar projection for essentially unit-bounded measurable inputs on ordered models. For $s\ge2$, take a model of filtration length $s-1$ and $0<\delta\le 1$. If the Haar cube average of order $s$ has magnitude at least $\delta^{2^s}$, a normal quotient of dimension at most $C_s t^{s-2}$ captures at least $(\delta/2)^{C_s}$ squared norm of the conditional expectation. The proof controls the filtered layers and the joint tensor cost. [OrdersDescentCompact](OrdersDescentCompact.lean) gives the character subgroup statement for compact connected abelian groups.

## Paper conventions

[OrdersPaper](OrdersPaper.lean) gives `normalized_paper` and `optimal_paper` with the commutator $x^{-1}y^{-1}xy$ and correlation written as $|\mathbb E_x f(x)F(a^x\Gamma)|$. [Negating the ordered basis](OrdersPaperBasis.lean) negates the coordinates, preserves the integer lattice and changes the Lie coefficients by a sign. The [two distances](OrdersPaperMetrics.lean) are unchanged. Conjugation of the readout absorbs the conjugate in the earlier formulation.

## Bounded coefficients and sharpness

The following declarations in `Cyclic.Orders.Companion` take labels defined on the stated finite subset and use the forward difference, positive at the last vertex. Put $Q=2+d+\log_2(2BMK)$ for input side $B$, at most $M$ distinct labels and $d$ input generators.

- [height_on](OrdersCoefficientsCompanionOn.lean) controls the generator count and the coefficient sizes at once. The generators are labels of retained points divided by one positive integer $D$. Their number is at most $d+C_k\log_2(2K)^{k-1}$. Both $D$ and the absolute integer coefficients are at most $2^{Q^{C_k}}$.
- [metric_on](OrdersDenomCompanion.lean) allows a symmetric subadditive cost invariant under nonzero rational scaling, including infinite costs. It gives at most $Q^{C_k}$ generators and multiplies the error radius by at most $Q^{C_k}$. Each generator is an original label or input generator divided by a common positive integer.
- [sharpness_on](OrdersLowerCompanionPaper.lean) gives the matching exponent on products of cyclic groups and on prime cyclic groups. In the prime case the same subset also admits a scalar integer label that forces the generator lower bound for progressions of bounded side. The proof uses one monomial coordinate per choice of one variable from each block and [finite avoidance](OrdersOrderedCompanion.lean) for the scalar label.

## External presentations and the lower bound

[OrdersMalcevTraditional](OrdersMalcevTraditional.lean) proves `Cyclic.Orders.Nil.Malcev.traditional_lower` for a Lie group with its own smooth ordered chart, one-parameter subgroups, filtration and lattice. The [frame](OrdersMalcevDefs.lean) requires sorted positive weights adapted to a descending filtration, the commutator inclusion, the ordered factorization and the equivalence of lattice membership with integral coordinates. It requires continuity of multiplication in coordinates, which follows from a smooth group chart. The lattice is supplied as a subgroup.

[Frame.law](OrdersMalcevLaw.lean) derives the rational weighted multiplication law from these data. The proof takes iterated differences, extracts coordinates layer by layer, interpolates on the [integer grid](OrdersBracketMalcev.lean) and uses [continuity](OrdersFibreMalcev.lean) to extend the identity. [Lie coefficients](OrdersUnitsMalcevIntrinsic.lean) are computed in the external tangent basis. [Transport](OrdersMalcevTransfer.lean) preserves the readout values and all budgets for either commutator convention and either quotient metric.

An integer segment can satisfy the iterated-difference condition or send affine cubes to group cubes. A periodic quotient map can send affine cubes to projected group cubes, with a separate lift for each cube. These are the [external tests](OrdersMalcevTests.lean). [Malcev.minimum](OrdersMalcev.lean) gives the least exponent $s-2$ for this class for every $s\ge2$. For $s\ge3$, `traditional_lower` gives one family for every $0<\delta\le1/4$, chosen before the bounds on the competitor. The prime threshold can depend on those bounds.

For the scalar rank obstruction, [sharpness_radix](OrdersLowerCompanionRadix.lean) also permits any sufficiently large positional radix. The threshold is existential.

## Sparse agreement for all cyclic powers

[OrdersNearFourModuli](OrdersNearFourModuli.lean) proves `Cyclic.Orders.NearFour.sparse_moduli` for every group $(\mathbb Z/N\mathbb Z)^b$ with $N\ge1$. For fixed positive $k,b$, at least a $1/K$ fraction of exact internal cubes gives exact agreement on a subset of ambient density at least $K^{-C}$. The degree is at most $k-1$. The dimension and the logarithms of the presentation height and lift bound are at most $C\log_2(2K)^C$.

The [transfer](OrdersLowerNearFourAllModuli.lean) applies the large-prime result to complete blocks in a larger cyclic group. Restricting the lifted base and increments keeps the vertices inside the tiled region. Averaging selects a block for descent. This proof works with any finite large-prime threshold.

The [spectrum refinement](OrdersGowersNearFour.lean) retains the originally selected frequencies on a positive fraction of a one- or two-variable domain and makes their real lifts Freiman on each coordinate line.

## Fourth-order and interval refinements

[OrdersNearFour](OrdersNearFour.lean) gives the normalized cyclic fourth-order conclusion with dimension at most $C_\varepsilon\log_2(2/\delta)^{2+\varepsilon}$ for each fixed $\varepsilon>0$. The witness has both height bounds one, least period $N$ and normalized readout. The proof uses the [two-variable representation](OrdersNearFourPairs.lean), [positive selection](OrdersLayersNearFourPairs.lean), [shared progression samples](OrdersDescentNearFour.lean) and [transfer to all cyclic groups](OrdersNearFourDyadic.lean).

[OrdersIntervals](OrdersIntervals.lean) proves the interval versions of the all-order theorems. Its relative uniformity norm divides the norm of the zero extension to $\mathbb Z/(8N)\mathbb Z$ by the norm of the interval indicator there. The test is restricted to $[0,N)$, and the ambient orbit has least period $8N$. The least exponent for polynomial segments is $s-2$ on intervals as well.

## Higher orders

[Further results](../../Further-results.md) collects the conditional reductions and supporting lemmas. In particular, [combined_five_of_test](OrdersJointFive.lean#L97) takes `TripleTest` as a hypothesis. No joint conclusion for all orders is asserted.

## Verification

Use the [replay instructions](../../README.md) from the supplement root. The [selection](nanoda.json) lists the declarations for the independent check. The [original instructions](../../verification/readmes/cyclic-orders.txt) are preserved for comparison with the historical source hashes.
