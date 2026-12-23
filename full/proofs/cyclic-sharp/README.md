# The sharp dimension bound for the cyclic fourth Gowers norm

[The cyclic theorem](SharpDirect.lean) is unconditional. For every cyclic group order $N\ge 1$ and every unit-bounded input with fourth norm at least $\delta>0$, a linear orbit with $N$ as a period has correlation at least $(\delta/2)^C$ in dimension at most $C\log_2^2(2/\delta)$. Both heights are at most two. The Lipschitz bound is a finite function of the threshold alone.

The [joint result](../cyclic-orders/OrdersExactFour.lean#L33) in §101 additionally gives normalization, unit heights and least period $N$.

## The matching lower bound

[SharpOptimal](SharpOptimal.lean) packages the upper and lower results as `Cyclic.Sharp.optimal_dimension`. Fix $0<\delta\le 1/4$. A dimension budget that works for all group orders must be at least $\log_2^2(2/\delta)/8$, even for an arbitrarily small fixed positive correlation and arbitrarily large fixed Lipschitz bound.

The more precise [segment obstruction](SharpLower.lean), `Cyclic.Sharp.segment_lower`, gives a single family of modulus-one functions of fourth norm at least $4^{-r}$ for each $r\ge1$. On large primes the correlations tend uniformly to zero for competitors in dimension less than $r+\binom{r+2}{2}$, at every fixed Lie rationality and Lipschitz bound. Competitors can use either of the two quotient metrics. Their integer curves need no periodicity. The formal statement uses the same degree-at-most-three coordinate models as the upper theorem.

The example uses translations on polynomials of degree at most two in $r$ variables. [Independent horizontal velocities](SharpCoordJoint.lean) give periodic orbits. A [finite positive-definite window](SharpShortWindow.lean) keeps the selected clocks on a chart where the phase is cubic on cubes. [The uniform test estimate](SharpObstructionUniform.lean) handles periodic competitors.

For general integer curves, [suspension](SharpControlClock.lean) introduces a clock of velocity $1/p$. On each clock fibre the competitor sees only one evaluation of a polynomial. This evaluation is a homomorphism on the subgroup of zero clock displacement. The [dimension argument](SharpDenomClock.lean) uses the dimension of this evaluation target. It gives a central translation that preserves the competitor and changes the sign of the test on the fibre. A [finite partition of the clock](SharpPartnersClockCancel.lean) proves cancellation. This keeps the full threshold for [nonperiodic segments](SharpObstructionExact.lean).

## Fourier rank on tori

The [upper bounds](SharpTorus.lean) hold on every finite-dimensional torus with normalized Haar measure, for complex functions of essential supremum at most one. The exponents are independent of the dimension.

- `Cyclic.Sharp.torus_four` gives a rational subspace of dimension at most $C\log_2^2(2/\delta)$ when the fourth Gowers norm is at least $\delta$.
- `Cyclic.Sharp.torus_three` gives dimension at most $C\log_2(2/\delta)$ for the third Gowers norm.
- Both bounds retain at least $(\delta/2)^C$ of squared Fourier mass. The sum is over all integer points of the rational subspace. The finite witnesses are `haar_four` and `haar_three`.

The [lower example](SharpDescent.lean) is `Cyclic.Sharp.Lower.affine4`. Given positive integers $r,M$, it has fourth norm at least $2^{-5r}$ on a torus of dimension $r^2+1$. Every rational affine slice of dimension less than $r^2$ carries at most $2/M$ of squared Fourier mass. One horizontal circle encodes two blocks of digits. The other coordinates see their pairwise products. This gives the quadratic logarithmic obstruction even for an arbitrarily small positive target mass at a fixed threshold.

[The projection theorem](SharpProjection.lean) is unconditional. For every ordered coordinate model of degree at most three, an essentially bounded unit-disk function with Haar fourth norm at least $\delta$ has a quotient of dimension at most $C\log_2^2(2/\delta)$ on which its conditional expectation has squared norm at least $(\delta/2)^C$. The subgroup is closed, connected, normal and rational. Lean checks cocompactness of the intersection lattice and discreteness of the projected lattice. The dimension is computed using a [logarithmic chart on the quotient group](SharpCoordKernelChart.lean). The conditional expectation uses the Borel sigma-algebra pulled back along the actual quotient map.

[SharpHaar](SharpHaar.lean) proves the continuous Haar test theorem for every three-step coordinate model.

## Structure

[Finite Fourier conventions](SharpDefs.lean) keep integer labels separate from residues. For a fixed finite support, [the cuts](SharpDenom.lean) work on every sufficiently large prime grid. [Graph selection](SharpGowers.lean), the [weighted quadruple lemma](SharpNetwork.lean) and [the fibre calculation](SharpPartners.lean) give the two [grid estimates](SharpLinkFinite.lean). The threshold for the grid size may depend on the support. The rank and mass exponents do not.

[Exact integration of trigonometric polynomials](SharpShortGrid.lean) transfers the result to Haar cube averages. [Approximation](SharpLinkApprox.lean) and [the measurable limit](SharpLinkMeasurable.lean) give the statements for essentially bounded functions. They use Mathlib's product torus and multivariate Fourier coefficients.

## Other checked results

[Bounded readouts](SharpDescentReadout.lean) turn the torus Fourier mass into correlation with a bounded Lipschitz function of the selected characters. This formulation allows an arbitrary finite Lipschitz constant. For a Lipschitz input, [the quantitative version](SharpDescentQuantitative.lean) gives an even stronger conclusion. It keeps the full selected mass as correlation, and the decoder's Lipschitz constant is at most the number of output coordinates times that of the input.

[Euclidean rank](SharpPartnersQuadAC.lean) bounds dimension using an additive quadruple coupling of an absolutely continuous subprobability. The proof passes through continuous compactly supported densities and [discrete grids](SharpNetworkEuclid.lean). The [matrix coefficient bound](SharpGowersMatrix.lean) produces such couplings from weakly measurable families of vectors.

[Integral wedges](SharpDenomSparse.lean) and [the shift group](SharpCoordSparse.lean) give the algebraic ingredients for sparse embeddings. [Period transfer](SharpControl.lean) uses the prime inverse theorem proved in [SharpDirect](SharpDirect.lean).

## Three-step Haar cubes and cyclic transfer

The [Haar measure and four-cube law](SharpCoordHaar.lean) use the triangular coordinates of each model. [Disintegration](SharpCoordHaarSplit.lean) and [vertical Fourier expansion](SharpDescentCover.lean) express a large top-frequency contribution as an integral over an abelian extension. [The conditional estimate](SharpCoordConditional.lean) controls the first edge by the rank of an alternating form on the connected kernel.

[Selection](SharpLinkSelection.lean) proves that a large fourth average supplies a set of active labels with a positive signed contribution. The chosen basis consists of active columns or differences of actual labels. Its size and each restricted rank are linear in the threshold exponent. The common radical has codimension at most quadratic in this exponent. [Realization](SharpLinkRealization.lean) shows that restricting all vertices to the selected set and changing phase preserves a large integral.

[Restriction](SharpPartnersRestriction.lean) and [Fourier selection](SharpDescentFibreRadial.lean) retain a fourth moment on a connected subtorus. [The alternating form estimate](SharpLinkObstruction.lean) uses the real projection of a second extension. When this form vanishes, [the discrete projection](SharpLinkBand.lean) supplies the final Fourier cut. [The resulting test](SharpLinkTest.lean) has a sparse realization in the required dimension.

## Direct prime transfer

[SharpDirect](SharpDirect.lean) proves `Cyclic.Sharp.cyclic_four` without any regularity or equidistribution hypothesis. There is a single absolute exponent for dimension and correlation. The Lipschitz budget may depend arbitrarily on the threshold and is fixed before the period. The test has modulus at most one. The periodic orbit and both metric bounds use the same model, with Lie and group heights at most two.

Here is the path from the Haar theorem to prime periods.

1. [A cycle](SharpBalanceDefs.lean) is an ordered polynomial on the integers, zero at the origin and periodic modulo the lattice. At weight $k$ a test is a nonzero integer row on that layer annihilating all unit commutators of total weight $k$. It detects whether its value on the $k$th difference at zero is integral.
2. [Equidistribution](SharpGowersDistributed.lean) uses finitely many such tests for each requested accuracy. It follows by induction on degree. For a nonzero top frequency, square the mean and average the autocorrelations over shifts. The [paired model](SharpGowersPair.lean) has lower degree and the paired readout has zero Haar mean. The exceptional shifts are [rare](SharpPartnersRare.lean). The key [skew pairing estimate](SharpShortEscape.lean) subtracts two pairs of hits. Their fractional differences have integral alternating pairing. Simultaneous approximation then places the hits near one character level and a finite second moment bounds their proportion.
3. [Counting four-cubes](SharpNetworkCounts.lean) uses the same result on the cube model. A single integral direction contracts a finite list of nonzero cube tests to nonzero tests on the original model. Average on the resulting lines and then over their translates.
4. [A resonance](SharpControlReduce.lean) lowers the sum of the weights. An integral change of basis and a lattice-valued binomial correction isolate the exceptional coordinate. Remove it at weight one or lower its weight otherwise. The map back to the original quotient respects the lattice. [Induction on this sum](SharpBalanceBranch.lean) leaves a finite list, chosen before the prime.
5. [The decision step](SharpBalanceDecision.lean) tracks a bounded approximation to the original function. If its fourth norm is small, the residual has large norm. The previously proved [weak inverse theorem](../cyclic-u4/CyclicInverse.lean) supplies a useful update from a [finite family](SharpBalanceWeak.lean). If the approximation has large norm, apply the Haar theorem using the point and cube estimates above. The resulting test either correlates with the input or supplies a useful update to the approximation. Each failure lowers [the squared error](SharpPartnersDrop.lean) by a fixed positive amount. The [iteration](SharpBalanceIterate.lean) therefore has bounded depth.
6. The final [prime family](SharpBalanceDirect.lean) has the dimension bound from the Haar theorem. The number and dimensions of the intermediate approximations affect the prime threshold. [Suspension and block transfer](SharpControl.lean) give every group order.

[SharpCyclic](SharpCyclic.lean) also retains a separate conditional route through [finite-test regularity](SharpRegularDefs.lean), allowing a residual of modulus two. The direct argument needs no such hypothesis.

## Verification

Use the [replay instructions](../../README.md) from the supplement root. The [selection](nanoda.json) lists the declarations for the independent check. The [original instructions](../../verification/readmes/cyclic-sharp.txt) are preserved for comparison with the historical source hashes.
