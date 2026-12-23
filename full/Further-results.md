# Higher-order reductions and auxiliary results

[Main theorems](proofs/cyclic-orders/README.md) · [Scope and conventions](REVIEW.md)

These notes describe further constructions in the all-orders project. The joint theorem above order four is open. In particular, [combined_five_of_test](proofs/cyclic-orders/OrdersJointFive.lean#L97) assumes `TripleTest`.

For the unconditional results in small orders, see [the joint witness](#general-arity-and-the-joint-bound-through-order-four). For the fifth-order reduction start with [the restart](#restarts-and-response-tests). The remaining sections follow the original development order. A conclusion obtained from a test or a certificate retains that hypothesis until it is proved.

1. [Restarts and response tests](#restarts-and-response-tests)
2. [Denominators and the fifth-order frequency graph](#denominators-and-the-fifth-order-frequency-graph)
3. [Projected measurements and integer progressions](#projected-measurements-and-integer-progressions)
4. [Three-variable comparisons](#three-variable-comparisons)
5. [Noise and scaled slopes](#noise-and-scaled-slopes)
6. [Reconstruction and the fifth-order arithmetic statement](#reconstruction-and-the-fifth-order-arithmetic-statement)
7. [Pair layers and dual probes](#pair-layers-and-dual-probes)
8. [Mixed products and period frames](#mixed-products-and-period-frames)
9. [Diagonal averages and phase decomposition](#diagonal-averages-and-phase-decomposition)
10. [General arity and the joint bound through order four](#general-arity-and-the-joint-bound-through-order-four)
11. [Sampling and crossing estimates](#sampling-and-crossing-estimates)
12. [Filtered arrays and polynomial lifts](#filtered-arrays-and-polynomial-lifts)
13. [Guarded phases and changes of coordinates](#guarded-phases-and-changes-of-coordinates)
14. [Radix coordinates and cube averages](#radix-coordinates-and-cube-averages)
15. [Integral corrections and simultaneous measurements](#integral-corrections-and-simultaneous-measurements)

## Restarts and response tests

### Single-graph restart at every fixed order

Import [OrdersFlagScale](proofs/cyclic-orders/OrdersFlagScale.lean). Let $r=s-2\ge 2$ and $L=\log_2(2K)$. The theorem `Cyclic.Orders.Flag.single_graph_restart` assumes [one measured graph](proofs/cyclic-orders/OrdersFlagDefs.lean) for a complex one-bounded function on a sufficiently large prime cyclic group. The graph has $O(L)$ active character lifts with polynomially many joint additive defects, a clock, and at most $A L^{(r+1)/2}$ passive characters. On a popular family of steps, a true large Fourier coefficient of the forward derivative must agree locally modulo one, up to the indicated Lipschitz error, with a real multilinear form plus terms each missing a step. Coefficient heights are unrestricted. The same conclusion follows from [average fourth mass on tracked frequencies](proofs/cyclic-orders/OrdersDropFlagGraph.lean).

The output is one test $Q$ with $\|fQ\|_{U^{r+1}}\ge (2K)^{-C}$. Its jointly Lipschitz decoder lives on a product of at most $C L^r$ bounded-size blocks of degree at most $r+1$, evaluated on the integer representatives. In particular $r=3$ allows $O(L^2)$ passive directions and returns an ordinary fourth norm on a product of $O(L^3)$ blocks. Producing the graph from a large higher uniformity norm is a separate hypothesis.

* [Fourth-power symmetrization](proofs/cyclic-orders/OrdersGowersFlag.lean) keeps the auxiliary translations under the averages. [Projection](proofs/cyclic-orders/OrdersDescentFlag.lean) reconstructs an ordinary character tuple with a controlled joint alphabet.
* [The mixed derivative](proofs/cyclic-orders/OrdersLayersFlagIntegral.lean), [uniform skew tests](proofs/cyclic-orders/OrdersLowerFlag.lean) and [the rounded frequency](proofs/cyclic-orders/OrdersApexFlag.lean) give one common error progression.
* [Coherent masks](proofs/cyclic-orders/OrdersRectFlag.lean) and [a common translate](proofs/cyclic-orders/OrdersCoefficientsFlag.lean) reduce to [simultaneous box smoothing](proofs/cyclic-orders/OrdersNetworkFlag.lean). The [complex diagonal](proofs/cyclic-orders/OrdersFlagRestart.lean) recovers the ordinary norm. No hypothesis about a second graph on the demodulated signal occurs.
* The [relative packet lemmas](proofs/cyclic-orders/OrdersRelativePacket.lean) separately prove heredity on all subsets of both line orientations and conditional tracking of the entire squared packet mass given the tube equations. These lemmas leave the period-pair input open.

### From a prime restart to a single normalized witness

[OrdersJointFive](proofs/cyclic-orders/OrdersJointFive.lean) proves a conditional reduction for the fifth norm. `Joint.triple` produces an actual heavy frequency for a real input on a popular set of triples, with literal Freiman identities in each of the three directions. The restriction argument in [OrdersJointSpectrum](proofs/cyclic-orders/OrdersJointSpectrum.lean) works in arbitrary arity.

The remaining input `Joint.TripleTest` requires a bounded test of the fourth derivative average with polynomial correlation. Every translated diagonal restriction at slope $-1/24$ must have the complete-block realization in [OrdersJointBlock](proofs/cyclic-orders/OrdersJointBlock.lean), with cubic dimension in the incoming bit scale and linear log Lipschitz cost. The [complex diagonal](proofs/cyclic-orders/OrdersJointDiagonal.lean) gives the ordinary fourth-norm restart using $24^3$ copies. The verified fourth-order prime theorem supplies the lower factor before cyclic transfer. The product keeps the clock, the exact return time and both unit heights. [OrdersJointRate](proofs/cyclic-orders/OrdersJointRate.lean) quantifies this step at every higher order. The reduction does not supply the exterior test.

### Posterior pinning and exceptional codegrees

[OrdersPinChain](proofs/cyclic-orders/OrdersPinChain.lean) proves the matched-difference estimate for a chain of any positive length, with exact nonnegativity for arbitrary phases. The [row bound](proofs/cyclic-orders/OrdersPinSuccess.lean) works for every further weighting supported on eligible points. Use the probability of a successful second move to weight both endpoints of the first move. Dropping that weight at the initial point only increases the resulting integral. This gives a path bound $\alpha^3\theta^4$ and a [posterior lower bound](proofs/cyclic-orders/OrdersPin.lean) $\alpha^7\theta^4/D-\varepsilon$ with arbitrary acceptance weights.

[OrdersPinCover](proofs/cyclic-orders/OrdersPinCover.lean) retains the full exceptional opposite-pair cost $D^2\varepsilon$. Pruning only the terminal labels gives a centre within five edges of mass at least $\delta^3/(128P^4)$ when $32P^2D^2\varepsilon\le\delta^2$. The underlying relation need not be a metric. These are finite implications given the row comparisons and edge hypotheses. Constructing those inputs from a triple graph remains separate.

### Testing one frequency at a time

[OrdersPinExterior](proofs/cyclic-orders/OrdersPinExterior.lean) expands the full pairing as a sum over actual derivative frequencies. Every summand is nonnegative. [OrdersPinFive](proofs/cyclic-orders/OrdersPinFive.lean) gives the lower bound on the original selected atom along a five-edge path. The second site is frozen only after integrating both copies with the same report. A separate mean-error allowance handles boundary tapering.

[OrdersPinJoint](proofs/cyclic-orders/OrdersPinJoint.lean) derives the fifth-order simultaneous bound from a certificate of covered reports and controlled observations. The observation budget is fixed independently of the error needed on a path. The certificate remains a mathematical hypothesis.

### Sampling simultaneous pair responses on triples

[OrdersResponseSource](proofs/cyclic-orders/OrdersResponseSource.lean) keeps the original frequency graph. [OrdersResponseGrid](proofs/cyclic-orders/OrdersResponseGrid.lean) proves the density bound for all simultaneous completions, with exponent 64. [OrdersResponseSample](proofs/cyclic-orders/OrdersResponseSample.lean) freezes the actual partner shifts and exhibits the exact difference as three separately Freiman functions on the retained pair projections.

[OrdersResponseCapacity](proofs/cyclic-orders/OrdersResponseCapacity.lean) allows the private and common ranks to grow cubically in the bit count $n=t^b$. It uses $1+24b$ independent partners, chosen before the side exponent. [OrdersResponsePairs](proofs/cyclic-orders/OrdersResponsePairs.lean) and [OrdersResponseScalar](proofs/cyclic-orders/OrdersResponseScalar.lean) work with vector targets of arbitrary dimension. The proof separates integral discrepancies from the rational visible inputs before reversing the scalar encoding. [OrdersResponseSeed](proofs/cyclic-orders/OrdersResponseSeed.lean) uses one common box per seed, chosen before the shifts. These lemmas leave the response construction on measured words open.

### Uniform dilations and common charts

[OrdersDilation](proofs/cyclic-orders/OrdersDilation.lean) proves a uniform representation for every residue using two differences of a dense fibre and a common random dilation. One difference is a bounded digit sum on the sampled list. The error is uniform in the residue, and a union bound applies to any fixed finite menu.

[OrdersResponsePrepare](proofs/cyclic-orders/OrdersResponsePrepare.lean) fixes the density and chart constants before the private side budget. It prepares all three kinds of coordinate plane, samples a fixed number of partners, then fits the stacked responses on the three true pair projections. For a point retained in the last domain, the common box captures the private intersection with seed probability at least four fifths. The remaining input is a suitably small private menu for each partner.

### Short generators in arbitrary abelian groups

[OrdersGenerator](proofs/cyclic-orders/OrdersGenerator.lean) proves the following finite statement. Suppose $0\in S$, $K\ge4$, $R+1\le K^3$, and the sumset of length $K^5$ has at most $K^R$ elements. Then at most $R$ actual sums of length $K$ generate every $D x$ for $x\in S$ using coefficients of magnitude at most $K^8$, with a single $1\le D\le K^2$. The argument works in the presence of torsion.

[OrdersGeneratorBox](proofs/cyclic-orders/OrdersGeneratorBox.lean) gives the integral box and real target versions. In the real case, the output generators absorb the multiplier after it has been chosen.

### Two-part words on a private plane

[OrdersMenuPlane](proofs/cyclic-orders/OrdersMenuPlane.lean) chooses one list of generators for a given plane, orientation and seed. It covers the integral tensor words and the coded responses on that plane. Both parts are costed before dilation. The short coefficients use the centered seed columns tensored with the second basis. Swapping the factors uses the same theorem with a different index map.

[OrdersMenuResidual](proofs/cyclic-orders/OrdersMenuResidual.lean) proves the two tensor conditions from a successful code on a tag fibre. [OrdersMenuSum](proofs/cyclic-orders/OrdersMenuSum.lean) counts sums of the actual outputs, retaining the hidden residues of both parts. With $l$ seed columns, $i$ ordinary tensor entries and $d$ hidden entries, the rank is at most $(B+6)(l+i+2d)$ at precision $B K$ under the stated size bounds, independently of the dilation. [OrdersMenuLine](proofs/cyclic-orders/OrdersMenuLine.lean) gives the lower rank for a fixed line.

These statements require a chart and the indicated support and displacement conditions. Constructing the tag fibre and the supported words from the original graph is a separate step.

### One response for all replicas of a measured letter

[OrdersStarResponse](proofs/cyclic-orders/OrdersStarResponse.lean) takes a finite written word, a dense star at each endpoint, a reference, charts for the two affected pair terms, and the incidence identity on the stars. It selects the fibre before seeing the seed. Every successful code then gives a single corrected word whose response minus each shifted response is exactly the corresponding coordinate of the measured rectangle. The unchanged third term is arbitrary. The statement allows any finite number of written endpoints, with an explicit cost depending on that number.

[OrdersStarFibre](proofs/cyclic-orders/OrdersStarFibre.lean) bounds the fibre loss. It records first displacements relative to a single endpoint and then integer parts of two hidden words. [OrdersStarTravel](proofs/cyclic-orders/OrdersStarTravel.lean) computes both corrected tensors and [OrdersStarOutput](proofs/cyclic-orders/OrdersStarOutput.lean) puts all such outputs on one plane in the box fixed before choosing a code. The hidden coordinate bounds apply before dilation. A choice of simultaneous nominations and the global response identities are separate requirements.

### Simultaneous choices and field relations

[OrdersHistoricalReference](proofs/cyclic-orders/OrdersHistoricalReference.lean) retains all eight incidences with one fixed reference triple. Each retained corner has three dense stars in the original chart domain. Keeping that domain available for later words permits a single degree cut.

[OrdersNomination](proofs/cyclic-orders/OrdersNomination.lean) chooses a response for each value in the measured alphabet. [OrdersNominationFreeze](proofs/cyclic-orders/OrdersNominationFreeze.lean) intersects three such success events with the capacity event before fixing the seed, at cost at most a factor of two in density. [OrdersNominationDifferences](proofs/cyclic-orders/OrdersNominationDifferences.lean) covers signed aggregates of line differences satisfying the field relation in a single private box. This uses only the two supports per summand.

[OrdersNominationTransfer](proofs/cyclic-orders/OrdersNominationTransfer.lean) proves the three response error calculations given private box memberships and the common intersection implication. In particular the drift calculation restores the same two errors from the split calculation. These separate lemmas still need to be applied to the same data from the triple graph.

### From a fifth norm to the common reference lists

[OrdersHistoricalFifth](proofs/cyclic-orders/OrdersHistoricalFifth.lean) starts from a real one-bounded function on a sufficiently large prime cycle with fifth norm at least $2^{-A t^b}$. It constructs the actual heavy triple graph and a domain with private plane charts. Given a finite seed law and arbitrary private generator lists within the rank budget, it selects shifts, common boxes and a dense historical domain with all three decompositions and the capacity guarantee.

[OrdersHistoricalRegistry](proofs/cyclic-orders/OrdersHistoricalRegistry.lean) specifies the reference data on this domain. The three ordinary lists recover all six old projections. Annihilation of one joined list by a zero-mass word also kills its horizontal displacement and both full reference sections. The same live set has Freiman coordinates, dense historical stars and all eight reference incidences. [OrdersHistoricalMeasured](proofs/cyclic-orders/OrdersHistoricalMeasured.lean) identifies the response with the separately Freiman part of the chart. [OrdersHistoricalRate](proofs/cyclic-orders/OrdersHistoricalRate.lean) records the explicit ten-endpoint cost.

[OrdersNominationJoint](proofs/cyclic-orders/OrdersNominationJoint.lean) handles simultaneous choices under the stated local offer conditions. Constructing the private generator lists that supply all these offers, as well as converting the resulting responses to a fifth-order inverse theorem, remains separate.

### Private lists through a sampled triple

[OrdersPrivateReady](proofs/cyclic-orders/OrdersPrivateReady.lean) fixes the three plane families, the two orientations per plane and their lists before the partner shifts are sampled. The lists work for every translation, signed correction, and field relation with the given bounds. With $t^b$ ordinary bits, $O(t^{b+1})$ hidden and seed positions and fixed constants, [OrdersPrivateRate](proofs/cyclic-orders/OrdersPrivateRate.lean) bounds the private rank by $O(t^{2b+1})$. [OrdersPrivateGain](proofs/cyclic-orders/OrdersPrivateGain.lean) retains this input rank to give a common rank bound $O(t^{2b+2})$ in the capacity step.

[OrdersPrivateOffer](proofs/cyclic-orders/OrdersPrivateOffer.lean) uses the actual translated private charts to realize a response at every witness of a numerical label. Its hypotheses include the incidence equations, visible cancellation, and the private menu on the chosen orientation.

### One seed for all six orders of the three roles

[OrdersOrientedDefs](proofs/cyclic-orders/OrdersOrientedDefs.lean) records the historical and live domains, shifts, reference lists, private planes and incidence identities. [OrdersOrientedFreeze](proofs/cyclic-orders/OrdersOrientedFreeze.lean) constructs three responses at the same seed on a single dense subset under the specified sampling and size inequalities. The responses vanish at zero and either direction at the same numerical label uses the same response function.

[OrdersOrientedAll](proofs/cyclic-orders/OrdersOrientedAll.lean) imports the six orders. For example [OrdersSplit012](proofs/cyclic-orders/OrdersSplit012.lean) gives the two-term line decomposition when coordinate 2 varies. [OrdersDrift012](proofs/cyclic-orders/OrdersDrift012.lean) holds coordinate 0 fixed and treats independently supported differences in coordinate 1. The field test uses the digits of the original word, with at most one plus the visible dimension per replica. [OrdersOrientedRelation](proofs/cyclic-orders/OrdersOrientedRelation.lean) applies to an arbitrary signed relation at one occupied label.

The written letters here use ten slots, with zero coefficients and repetitions allowed. The line support condition includes every written slot. The size hypotheses of the seed selection are explicit and must be met when applying this result.

### Ten-endpoint first response at polynomial precision

[OrdersChoice](proofs/cyclic-orders/OrdersChoice.lean) proves the simultaneous first response for an arbitrary real vector target on a dense separately Freiman triple. The three chart sizes and density powers precede both the line word budget and relation horizon. Each live response uses at most $(2C+L)t^b+1$ ordinary coordinates per role, $C t^{b+1}$ hidden positions and a common box of rank at most $K t^{2b+2}$. Its coefficients have magnitude at most $2^{t^b}$, with the stated additional bit cost for aggregate differences.

[OrdersChoiceFifth](proofs/cyclic-orders/OrdersChoiceFifth.lean) gives the same structure starting from a real one-bounded function with large fifth norm at a sufficiently large prime. [OrdersChoiceResult](proofs/cyclic-orders/OrdersChoiceResult.lean) retains the original signal, inclusion of the final domain, same seed, all six split and drift laws and the arbitrary measurement relation in one witness.

The subsequent arithmetic and analytic steps from the frequency graph to an inverse witness remain separate.

### Exact homomorphisms from recurrent words

[OrdersClockReturn](proofs/cyclic-orders/OrdersClockReturn.lean) applies the construction directly to the ten-endpoint return with one explicit gap bound. [OrdersClockAll](proofs/cyclic-orders/OrdersClockAll.lean) uses the same short-period quotient for every anchor and all six orders. For each recurrent written letter it constructs an additive homomorphism on the entire prime cycle, approximating the response difference on every pair in the given support. [OrdersClockCatalog](proofs/cyclic-orders/OrdersClockCatalog.lean) gives equality on a dense common support with identical readings at the stated gap. [OrdersDriftRestore](proofs/cyclic-orders/OrdersDriftRestore.lean) returns a small error in the original real subgroup to an integral word in the common generators.

[OrdersClockLinear012](proofs/cyclic-orders/OrdersClockLinear012.lean) illustrates the comparison. Field coefficients multiply the arguments of the homomorphisms. The signed tests still use only short words on the separate supports. [OrdersClockBox](proofs/cyclic-orders/OrdersClockBox.lean) tests a basis and one extra vector, giving at most one generator per visible digit with the original integer coefficients. Each orientation uses at most the replica count times one plus the visible rank bound. Pooling across different anchors is a subsequent step.

### Pooling private boxes in prime torsion

[OrdersPool](proofs/cyclic-orders/OrdersPool.lean) gives one set containing the intersections for at least $99/100$ of tuples of $1+8b$ independent draws. Private rank at most $A t^b$ and $A t^b$ bits per coefficient give rank at most $C t^{b+1}$ and $8 t^b$ bits per coefficient in the common set. The simultaneous signed sumset up to length $2^{A t^b}$ has at most $\exp(C t^{2b+1})$ elements. The prime exceeds $2^{2t^b}$. The ambient group can be infinite.

[OrdersPoolPower](proofs/cyclic-orders/OrdersPoolPower.lean) selects a convolution power with a small entropy increment. Pinsker's inequality and the overlap argument in [OrdersPoolOverlap](proofs/cyclic-orders/OrdersPoolOverlap.lean) make every accepted shift small for that one power. Telescoping handles the full prescribed length. [OrdersPoolCapture](proofs/cyclic-orders/OrdersPoolCapture.lean) puts all sums in the differences of two large atoms. Finally [OrdersPoolShort](proofs/cyclic-orders/OrdersPoolShort.lean) applies the short-generator result and removes the small common multiplier in prime torsion.

### A common reference domain and the images of relations

[OrdersCommonFifth](proofs/cyclic-orders/OrdersCommonFifth.lean) obtains the reference data from a real one-bounded function with large fifth norm on a sufficiently large prime cycle. [OrdersPilot](proofs/cyclic-orders/OrdersPilot.lean) selects the shifts inside one occupied fibre and uses a second incidence to return to a common domain. [OrdersPilotTasks](proofs/cyclic-orders/OrdersPilotTasks.lean) iterates this step on nested domains. The bounds on ordinary coordinates and retained density precede the later choices of word costs and recurrence threshold.

[OrdersProbeTriple](proofs/cyclic-orders/OrdersProbeTriple.lean) retains all 27 incidences with two distinct references per coordinate. [OrdersActivatedRelation](proofs/cyclic-orders/OrdersActivatedRelation.lean) handles signed relations of actual recurrent measurements supported at both references. The entire subgroup generated by evaluations of such relations has a simultaneous cover. [OrdersCommonCount](proofs/cyclic-orders/OrdersCommonCount.lean) gives the finite real alphabet estimate under the stated small-error condition, lifting only differences in one translate. [OrdersCommonRate](proofs/cyclic-orders/OrdersCommonRate.lean) bounds the logarithmic translate count by a constant times $t^{3b+2}$.

The later replacement of the active measurements and the control of the final mixed discrepancies are separate steps.

### Actual and formal letters, and the discrepancy count

[OrdersActivationReturn](proofs/cyclic-orders/OrdersActivationReturn.lean) selects short generators from the measured alphabet of the anchored return. The same integral presentations define clock columns. [OrdersActivationWord](proofs/cyclic-orders/OrdersActivationWord.lean) charges the length of the expansion before passing to the relation subgroup. [OrdersFiveEndpoints](proofs/cyclic-orders/OrdersFiveEndpoints.lean) translates five signed endpoint differences into the ten written slots, retaining the support of every endpoint. [OrdersSymbol012](proofs/cyclic-orders/OrdersSymbol012.lean), [OrdersSymbol021](proofs/cyclic-orders/OrdersSymbol021.lean) and [OrdersSymbol120](proofs/cyclic-orders/OrdersSymbol120.lean) construct the actual letters from recurrence and the indicated ordinary equations.

[OrdersActivationInput](proofs/cyclic-orders/OrdersActivationInput.lean) states the coordinate hypotheses for the mixed tensor. An actual letter requires the clock row on its measurement. A formal zero-output letter only requires the constant row and the bounded kernel condition. [OrdersActivationCount](proofs/cyclic-orders/OrdersActivationCount.lean) gives a single real alphabet with log size $O(t^{3b+2})$ for all bounded words of zero mixed input under these hypotheses. It does not assume that a formal letter occurs on the original graph.

The construction of these coordinate presentations from sparse metric interpolation remains a separate obligation. [OrdersActivationReduction](proofs/cyclic-orders/OrdersActivationReduction.lean) gives the exact reduction to scalar outputs with the same generator list and the same hidden residues.

## Denominators and the fifth-order frequency graph

### Variable denominators on integer boxes

[OrdersRectify](proofs/cyclic-orders/OrdersRectify.lean) treats a function to an abelian group with roots, with additive errors measured through an additive map from a real normed vector space. The short part of the kernel lies in a subspace killed by that map. A different integer up to $M$ may work at every internal sum. On the inner box of side radii divided by $1000d$ the theorem gives one additive function, with a pointwise multiplier at most $M^{102}$ and an error bound independent of all side lengths. The required gap bounds are explicit. [OrdersRectifyUnbased](proofs/cyclic-orders/OrdersRectifyUnbased.lean) also gives a version `rectified` without roots, with one preliminary multiple on the original function.

[OrdersRectifyBezout](proofs/cyclic-orders/OrdersRectifyBezout.lean) corrects the torsion cocycle directly. Take the gcd of the multipliers with rare surviving defect and apply the same Bézout combination to their modal corrections. Large Bézout coefficients cause no loss in the pointwise order. [OrdersRectifyCharge](proofs/cyclic-orders/OrdersRectifyCharge.lean) bounds both the gcd and the orders by testing individual prime valuations.

[OrdersRectifyInterval](proofs/cyclic-orders/OrdersRectifyInterval.lean) handles the small-error case on an interval by keeping the endpoint carry as an exact cocycle. The slope realizes the endpoint exactly. No division in the target is needed here.

[OrdersRectifyGrid](proofs/cyclic-orders/OrdersRectifyGrid.lean) proves the scaled smallness test for a homomorphism on fine coordinates using differences restricted to a marked set. The same integer up to the inverse density bound works for every coordinate.

[OrdersChoiceAlphabet](proofs/cyclic-orders/OrdersChoiceAlphabet.lean) starts with an actual real signal of large fifth uniformity norm. It obtains the common sets of discrepancy values proved in the previous section for all sufficiently short mixed relations satisfying the indicated row presentations. Constructing those presentations is still separate.

### Slopes from five pairs on sparse lines

[OrdersCatalogueRestriction](proofs/cyclic-orders/OrdersCatalogueRestriction.lean) proves `Joint.Catalogue.restrict`. Start from the ten-endpoint test `Lawful` with a per-word failure bound, the given box displacements, a long period gap and a lower density bound on each occupied line. On any further restriction of density at least $α$ it gives one multiplier, one additive slope per line and a coarse intercept, with retained density at least $(α^2-\text{waste})/\text{order}$. The order bound depends only on the progression length.

[OrdersCatalogue](proofs/cyclic-orders/OrdersCatalogue.lean) chooses the lists deterministically, greedily covering the rows which remain. For each displacement the candidate pairs are common to all rows. [OrdersGradient](proofs/cyclic-orders/OrdersGradient.lean) obtains a slope from two average defect estimates by comparing translated increments at common base points. The three-pair and five-pair comparisons clear variable denominators only in their own written words. [OrdersCatalogueSlopes](proofs/cyclic-orders/OrdersCatalogueSlopes.lean) controls failing rows for each fixed pair before endpoint averaging. [OrdersCells](proofs/cyclic-orders/OrdersCells.lean) chooses a reference per class across all rows, allowing arbitrarily many classes.

These results address one axis at a time. Applying them to the activated letters still requires the actual lift chart, the occurrence estimates and the subsequent two-axis comparison.

### Return on one axis of the anchored domain

[OrdersChartAny](proofs/cyclic-orders/OrdersChartAny.lean) proves `Joint.Response.Return.Anchored.fitted_any` on any subset of the marked triples. It takes the previously constructed short list, an additive scalar encoding, a period gap and the lattice chart. The chart must see the prescribed words. [OrdersChartGlobal](proofs/cyclic-orders/OrdersChartGlobal.lean) constructs one stable lift stack for all six orders at once. [OrdersChartData](proofs/cyclic-orders/OrdersChartData.lean) and [OrdersChartScale](proofs/cyclic-orders/OrdersChartScale.lean) allow any later sufficiently deep fine cutoff without changing the integer used in the endpoint comparison. [OrdersChartLaw](proofs/cyclic-orders/OrdersChartLaw.lean) proves the per-word exception estimate from recurrence on the actual triple domain.

[OrdersRectifyUniform](proofs/cyclic-orders/OrdersRectifyUniform.lean) treats the order of the entire inner torsion function as one integer. A shift that detects any surviving value forces a positive probability of detection on the base box. This yields a common multiplier of size at most the cube of the pointwise order bound. The argument gives simultaneous smallness on scaled axes in [OrdersChartUniform](proofs/cyclic-orders/OrdersChartUniform.lean) for marked inputs and [OrdersRectifyInterpolation](proofs/cyclic-orders/OrdersRectifyInterpolation.lean) for a popular translated box test.

[OrdersChartRate](proofs/cyclic-orders/OrdersChartRate.lean) makes the polynomial losses explicit. Write $u$ for the bit cost of the stable stack, $v$ for the incoming density exponent and $H$ for the original scale. For $N \ge P \ge v+2u+10$ the test needs a word horizon at least $27N+4$, recurrence exponent at least $90N$, and a gap at least $2^{3025N+8H+7}$. The multiplier is at most $2^{12305P}$, the retained density is at least $2^{-12307P}$ and the error is at most $2^{12353N+8H+10}$.

The conclusion here is a slope law on one axis. The two-axis comparison and construction of all the mixed coordinates are separate steps.

### Two slopes on the same pair set

[OrdersPlaneReal](proofs/cyclic-orders/OrdersPlaneReal.lean) proves `Joint.Response.fifth_planes` from a lower bound $2^{-A t^b}$ on the fifth norm of a real one-bounded function on a sufficiently large prime cycle. For fixed $b,A\ge 1$, it selects a genuine triple graph, the anchored data, and one ordinary stack. The stack width is $O(t^b)$ and the hidden list width per table is $O(t^{b+1})$. For each measured table it gives a common column list and scalar embedding for its two orientations. [OrdersPlanePlans](proofs/cyclic-orders/OrdersPlanePlans.lean) states the precise conditions, with a common lower bound on the period gaps and a freely adjustable final fine cutoff.

[OrdersPlaneRateBoth](proofs/cyclic-orders/OrdersPlaneRateBoth.lean) applies both slope estimates before choosing the completion. Thus one pair set carries both formulas with a common multiplier. Each retained pair has many completions in the saved triple domain. [OrdersPlaneSlice](proofs/cyclic-orders/OrdersPlaneSlice.lean) proves that a further restriction in the pair domain can be restored using that bound. The next step is comparing the two families of slopes to obtain a common mixed coefficient.

### A single model for a family of slopes

[OrdersComparisonBox](proofs/cyclic-orders/OrdersComparisonBox.lean) finds a common homomorphism using a finite list at each displacement. The list is fixed across rows. The index may vary. The proof restricts to successes before matching the index, so a constant success probability at the local fitting stage suffices independently of the list size.

[OrdersScaleProduct](proofs/cyclic-orders/OrdersScaleProduct.lean) gives the scaled error metric. [OrdersChartLater](proofs/cyclic-orders/OrdersChartLater.lean) lets later computations use lower densities under the same lattice split. [OrdersChartObservations](proofs/cyclic-orders/OrdersChartObservations.lean) detects errors by ordinary same-class differences with one reference per class. [OrdersChartRow](proofs/cyclic-orders/OrdersChartRow.lean) then passes back to the original slope coordinates by transposing only at integer inputs and choosing a common multiplier on the retained rows.

[OrdersChartCoefficients](proofs/cyclic-orders/OrdersChartCoefficients.lean) combines these steps for marked rows satisfying the stated density and scale inequalities. The projective test acts on the image of the trimmed coefficient vectors so dummy positions produce no error.

### Quantitative comparison on the measured table

[OrdersPlaneComparison](proofs/cyclic-orders/OrdersPlaneComparison.lean) applies the sparse two-axis comparison to the plan from the fifth uniformity norm. Starting inside any prescribed restriction at the indicated density, it gives one additive matrix and a coarse intercept for the first family of slopes. Both original equations still hold there. The completion bound used to return to actual triples also survives.

[OrdersChartReturn](proofs/cyclic-orders/OrdersChartReturn.lean) proves this comparison with explicit linear bit costs. The later chart uses the original fine and coarse coordinates. Only their side estimates change. [OrdersChartErrors](proofs/cyclic-orders/OrdersChartErrors.lean) records the required period gap and metric bounds.

### Lifting slopes in the product metric

[OrdersScaleMeasured](proofs/cyclic-orders/OrdersScaleMeasured.lean) obtains an affine formula on regular ordinary lifts for a whole slope vector. It starts with many internal quadruples having popular common neighbours and tests each slope on equal-class differences inside that common set. [OrdersScaleAffine](proofs/cyclic-orders/OrdersScaleAffine.lean) normalizes the radius before using the mixed metric lifting theorem. Precision is recovered simultaneously in all positions.

[OrdersScalePeel](proofs/cyclic-orders/OrdersScalePeel.lean) subtracts the first slope. [OrdersScaleExact](proofs/cyclic-orders/OrdersScaleExact.lean) shows that the resulting internal quadruples in the other direction remain exact. [OrdersScaleRestricted](proofs/cyclic-orders/OrdersScaleRestricted.lean) and [OrdersScaleCells](proofs/cyclic-orders/OrdersScaleCells.lean) control the final remainder inside each pair of coarse classes.

### The two affine terms and the coarse remainder

[OrdersScaleAssembly](proofs/cyclic-orders/OrdersScaleAssembly.lean) takes the two simultaneous slope laws, the common model for the first family, exact separate Freiman identities, and the listed numerical bounds for both affine lifts. It yields a decomposition on a further restriction, with one multiplier and one arbitrary function of the original coarse labels. Each directed term evaluates an affine function of ordinary lifts against the original integer inputs of the opposite variable. The two terms use the same pair set and the same coarse function.

### From the two terms to the measured identity

[OrdersDecodeReturn](proofs/cyclic-orders/OrdersDecodeReturn.lean) recovers the bi-affine plane identity on the selected subset of the measured pair table. It takes the stated affine bounds and an admissible period gap, with the same hidden columns as the original short list. [OrdersDecodeCoarse](proofs/cyclic-orders/OrdersDecodeCoarse.lean) moves the fractional part of the coarse correction into the bounded lift before using the additive retraction. The period gap is used once in this direction, after both integer evaluations.

[OrdersPlaneIdentity](proofs/cyclic-orders/OrdersPlaneIdentity.lean) applies this identity to an original measured table. For any selected orientation, the same short-list columns returned by the anchored construction are the columns in the recovered formula. Every pair in its domain has many completions in the input triple set. The theorem lists all bit, prime and period requirements explicitly.

### Measured identities from a large fifth norm

[OrdersPlaneFifth](proofs/cyclic-orders/OrdersPlaneFifth.lean) proves `Joint.Response.fifth_identity` for a real one-bounded input on a sufficiently large prime cycle, at every fixed base exponent and every sufficiently large scale. It chooses the genuine triple graph and prepares all six orientation tests. The gap exponent is prescribed after the size and density bounds, and the cutoff may still be enlarged. For each orientation, [OrdersPlaneReady](proofs/cyclic-orders/OrdersPlaneReady.lean) returns the vector identity on a popular set of genuine pairs with many completions, inside any subdomain above its input threshold. The coefficient list in that identity is exactly the short list for that orientation. This statement handles the orientations individually. Simultaneous restriction of the three measured tables, and the subsequent inverse theorem, are separate questions.

### Three simultaneous measured identities

[OrdersPlaneUniformFifth](proofs/cyclic-orders/OrdersPlaneUniformFifth.lean) exports `Joint.Response.fifth_activated` for a real one-bounded signal with fifth uniformity at least $2^{-A t^b}$ on a sufficiently large prime cycle. All three measured tables now use one triple subset, one ordinary stack, and the same coarse labels. [OrdersPlaneUniform](proofs/cyclic-orders/OrdersPlaneUniform.lean) gives the common bound $j$ on the three multipliers in bits, the new ordinary lifts, the hidden entries and the density loss. Here $j$ is at most a fixed multiple of $t^b$, chosen before the later word and recurrence budgets. The fine cutoff may still be enlarged after all of these choices.

[OrdersPlaneThree](proofs/cyclic-orders/OrdersPlaneThree.lean) uses orientations 102, 012 and 021 in order. Each pass keeps a restriction of the actual input triples. The scales for later passes take account of the earlier losses. These identities are the measured pair step of the fifth-order argument. Extending the resulting mixed alphabet and the analytic restart remain separate steps.

### Counting signed mixed inputs

[OrdersCapacityRatio](proofs/cyclic-orders/OrdersCapacityRatio.lean) bounds an arbitrary short signed sumset relative to a set of distinct short padding inputs, given the stated supply of pure directions. The bound uses the actual rank in each role. The upper and lower estimates have the same factor involving the modulus, which cancels in their ratio.

The upper count uses the original ordinary lifts. A determining column has fine entries equal to a linear readout of a short weighted sum of these lifts. One residue determines every entry of that sum modulo the integers. The remaining choices come from bounded integer offsets. The coarse positions and the constant entry are bounded separately. This proof also counts coarse-only formal letters and has no dependence on the shape of a lattice basis.

[OrdersCapacityFibre](proofs/cyclic-orders/OrdersCapacityFibre.lean) obtains the required supply when a direction recurs on a large family with few nuisance labels, distinct scalar readouts and a common direction. Subtracting the reference costs two letters. The estimate allows an empty support for a zero direction.

[OrdersCapacityOld](proofs/cyclic-orders/OrdersCapacityOld.lean) appends the old coarse tuple as bounded integral lifts of zero frequency. Any subsequent sufficiently short lattice split preserves those tags as functions of its coarse coordinates.

### Integral words on the final ordinary chart

[OrdersAlignPrepare](proofs/cyclic-orders/OrdersAlignPrepare.lean) includes the original visible tuple, the six directed ordinary lifts of the three measured tables, the old coarse tags and the clock in one stable chart. [OrdersAlignIntegral](proofs/cyclic-orders/OrdersAlignIntegral.lean) recovers literal integer lifts on same-class words. The horizontal and vertical calculations use the same measured columns.

[OrdersAlignReal2](proofs/cyclic-orders/OrdersAlignReal2.lean), [OrdersAlignReal1](proofs/cyclic-orders/OrdersAlignReal1.lean) and [OrdersAlignReal0](proofs/cyclic-orders/OrdersAlignReal0.lean) realize all three kinds of recurrent words on the actual support. [OrdersAlignCount](proofs/cyclic-orders/OrdersAlignCount.lean) bounds the error alphabet simultaneously over arbitrary collections of these words and the formal kernel inputs satisfying the stated order and cost bounds.

[OrdersCore](proofs/cyclic-orders/OrdersCore.lean) trims any incidence graph for a fixed word by maximizing edge density minus the cost of retaining endpoints. The loss is at most twice the degree threshold, and both degree estimates hold on the final graph.

### One packet for all the actual tests

[OrdersPackJoint](proofs/cyclic-orders/OrdersPackJoint.lean) combines the uniform discrepancy and growth estimates. For each of the three orientations and every legal written word, [OrdersPackComplete](proofs/cyclic-orders/OrdersPackComplete.lean) keeps the graph after deleting low-degree incidences and includes the true activated letters at every retained edge. It also includes every bounded formal kernel input. The same ordinary coordinates, three hidden lists and clock rows work for all of them.

[OrdersCapacityRepeated](proofs/cyclic-orders/OrdersCapacityRepeated.lean) isolates the desired hidden direction on a large fibre of the other integral labels. The resulting padding uses signed length at most six times the total number of hidden coordinates. No estimate on the number of legal words enters the relative growth exponent.

[OrdersPackFifth](proofs/cyclic-orders/OrdersPackFifth.lean) exports `Joint.Response.fifth_packets` directly from fifth uniformity on a sufficiently large prime, for a real one-bounded signal at the stated power threshold. For every fixed scale exponent $b$, and polynomial choices of the prescribed word lengths and final fine cutoff, each of the two bitsize estimates is $O(t^{3b+2})$. One packet satisfies both. The bound for ordinary coordinates remains linear in $t^b$. The resulting object is a finite input to the graph extension problem, with no assertion yet about the analytic restart.

### Uniform extension of short phase tests

[OrdersTestDyadic](proofs/cyclic-orders/OrdersTestDyadic.lean) proves uniform approximation by a single real additive readout on any finite integer graph with a zero anchor and injective padding. If the growth ratio is at most $2^J$ and $J+2\le 2^k$, tests through signed length $2^{4k+2s+16}$ at tolerance $1/16$ turn suffice for error $2^{-s}$ on every label. The graph dimension and the absolute cardinality of the padding do not occur in the required length.

[OrdersTestGrowth](proofs/cyclic-orders/OrdersTestGrowth.lean) compares a padded walk's collision estimate with Parseval on a sufficiently fine finite grid. [OrdersTestPrevious](proofs/cyclic-orders/OrdersTestPrevious.lean) samples the earlier witnesses together with the padding. [OrdersTestUniform](proofs/cyclic-orders/OrdersTestUniform.lean) compares their characters with one final character. Binary sums on the common good padding subset are distinguished by the last differing bit. This exceeds the relative growth bound if no single character works everywhere.

[OrdersGateCircle](proofs/cyclic-orders/OrdersGateCircle.lean), [OrdersGateBounded](proofs/cyclic-orders/OrdersGateBounded.lean) and [OrdersGateCorrect](proofs/cyclic-orders/OrdersGateCorrect.lean) convert this approximation into exact identities on shorter words. They apply to three cases, respectively a circle response with small representatives on words, a real response bounded only on words, and a real response integral on words. The last case supplies genuine lifted characters with unchanged short relation sums.

### Prescribed columns on an integer graph

[OrdersGateFit](proofs/cyclic-orders/OrdersGateFit.lean) works in an arbitrary abelian group. Given a representation of each measured discrepancy in prescribed columns, it produces bounded lifts congruent to genuine characters of the input. The evaluations of these same lifts on all shorter zero-input words are integral and give the prescribed group values in the original columns. The proof uses three applications of uniform extension. A reduced basis controls the short components without any numerical bound on the target group. [OrdersGateRestore](proofs/cyclic-orders/OrdersGateRestore.lean) restores their residues, including any torsion, before the final correction.

[OrdersGateRechart](proofs/cyclic-orders/OrdersGateRechart.lean) chooses the columns as sums of actual discrepancies, with a single positive multiplier. [OrdersGateScalar](proofs/cyclic-orders/OrdersGateScalar.lean) proves that the real residual vanishes on every shorter relation. These are word identities. Pointwise recovery of the residual is a separate step.

### Exact pointwise recovery on the same graph

[OrdersSlideExact](proofs/cyclic-orders/OrdersSlideExact.lean) proves that every real residual with the required exact short relation identities belongs to the span of small lifts from the input graph. The argument scales the residual once and sums the differences of approximations to consecutive multiples. In the finite-dimensional quotient by the span all natural multiples are bounded, forcing the class to vanish.

[OrdersSlideRank](proofs/cyclic-orders/OrdersSlideRank.lean) bounds the dimension of this span. It selects labels independent modulo a prime in the actual lattice of lift sums, multiplies the padding by that prime, and counts all digit choices together with the padding. The absolute size of the latter cancels. [OrdersSlideRecovery](proofs/cyclic-orders/OrdersSlideRecovery.lean) chooses one basis valid for all residuals. [OrdersSlideRechart](proofs/cyclic-orders/OrdersSlideRechart.lean) yields the full pointwise identity with no residual and with all congruences taken on the original graph.

[OrdersPadApply](proofs/cyclic-orders/OrdersPadApply.lean) accepts actual signed word padding, with no need for those words to be single input labels. If the two budgets are each at most $N R$ bits and the stated small logarithm conditions hold, it produces at most $2R$ lifts, side at most $2^{24N+6}$, and one multiplier between $1$ and $2^{2N}$. All statements use the entire original domain, including formal inputs.

### Exact arithmetic on all three packet directions

[OrdersFoldFifth](proofs/cyclic-orders/OrdersFoldFifth.lean) exports `Joint.Response.fifth_integral` from actual fifth uniformity on sufficiently large primes. For every fixed $b\ge 2$ at uniformity cost $O(t^b)$, the output is one character model on a complete packet. The bound on its width is $O(t^{2b+2})$. Every coordinate has a lift with $24t^b+6$ side bits, and one common multiplier has at most $2t^b$ bits. The constants include the chosen cutoff exponent, which is fixed before the large threshold.

This gives an exact identity for the retained word values, including the formal zero-output inputs. No assertion about the final restart or the dimension of its realization follows without the later steps.

## Projected measurements and integer progressions

### Projected ten-slot tests

[OrdersWallProject](proofs/cyclic-orders/OrdersWallProject.lean) realizes both the scalar measurement and all residue coordinates by the same representative modulo short periods. The lifted character readouts extend linearly from the integral blocks, so evaluation commutes with arbitrary integer weights. [OrdersWallTest](proofs/cyclic-orders/OrdersWallTest.lean) yields the projected estimate in every direction, with both completion bounds and the exceptional mass from the original packet. [OrdersWallFormal](proofs/cyclic-orders/OrdersWallFormal.lean) gives the same estimate on every allowed formal kernel input, with independent choices of the full or coarse-only block.

### Matching the five pairs

[OrdersInRangeChart](proofs/cyclic-orders/OrdersInRangeChart.lean) requires the small-discrepancy bound only for words whose individual pair differences lie in the actual grid range. Each test in the triangle and the five-pair endpoint comparisons has this property, including the raw endpoint. For the final chart, the secant identity therefore supplies exact equality of the coarse positions of each pair.

### From written tests to one slope

[OrdersEdgeRate](proofs/cyclic-orders/OrdersEdgeRate.lean) transports the input to a stable subset and applies the matched catalogue with the original full companion pair space. The two low-completion exceptions for a fixed written word cost at most twice their threshold. The one-axis multiplier and retained mass depend only on the density and lift budgets.

### Three slopes with a common multiplier

[OrdersTripleSlopeFifth](proofs/cyclic-orders/OrdersTripleSlopeFifth.lean) proves `Joint.Response.fifth_slopes` from fifth uniformity on sufficiently large primes for real one-bounded inputs. It gives three slope formulas for the same projected expression on one popular set. Each slope is additive in the fine coordinates of its axis. Its coefficients and coarse intercept can depend on the other two entries. The allowed gap can still be increased after seeing the packet.

These statements do not yet give estimates for the complementary discrepancies of the fitted coefficients.

### Removing one slope and testing its correction

[OrdersTrimPacketSwitch](proofs/cyclic-orders/OrdersTrimPacketSwitch.lean) keeps a pointwise formula at each set of peeled axes. It subtracts the current slope from the represented value and the fine part of its matrix contribution from the new coefficient. [OrdersWallQuadWitness](proofs/cyclic-orders/OrdersWallQuadWitness.lean) shows that for two neighboring inputs with the same coarse value the difference of their transverse quadruple discrepancies is a single allowed formal kernel letter. This statement holds with the other blocks present.

[OrdersContrastNew](proofs/cyclic-orders/OrdersContrastNew.lean) isolates the corrected coefficient in the metric comparison. [OrdersContrastChoose](proofs/cyclic-orders/OrdersContrastChoose.lean) fits one affine model per sufficiently dense plane, freezes a Freiman color on the retained incidences and freezes the multiplier across planes. Every surviving quadruple of the projected line has a scaled error bound. [OrdersMarkFit](proofs/cyclic-orders/OrdersMarkFit.lean) applies these results on the same triple domain. It gives scaled estimates for the new coefficient on one transverse direction. The estimates are conditional on the already removed coefficients, the local fit and the displayed scale assumptions.

### One complete slope removal

[OrdersBothStep](proofs/cyclic-orders/OrdersBothStep.lean) treats both orders of the complementary variables on the same triple domain. Restriction and multiplication preserve the first comparison while fitting the second. It also bounds actual evaluations on every surviving line, including lines parallel to the removed axis.

[OrdersPreserveTogether](proofs/cyclic-orders/OrdersPreserveTogether.lean) propagates the slope fits to the new expression. On a direction already removed it preserves small variation inside each coarse class. The new estimates use the same fine and coarse positions throughout.

[OrdersTrimSlopeRound](proofs/cyclic-orders/OrdersTrimSlopeRound.lean) combines these comparisons into one step on a set of axes, with an explicit schedule of density, multiplier and error costs. The hypotheses include ordinary stability, the preceding state, and the indicated quantitative metric and scale estimates. The step has no dependency on an analytic restart.

### Removing all three axes

[OrdersRemoveFifth](proofs/cyclic-orders/OrdersRemoveFifth.lean) exports `Joint.Response.fifth_removed` for a real one-bounded function on a sufficiently large prime cycle at fifth uniformity at least $2^{-A t^b}$ with fixed $b\ge 2$. The same projected identity gives one common multiplier, controlled quadruple discrepancies in both complementary directions for each of the three selected coefficients, and small variation on coarse classes in all three directions of the resulting remainder.

[OrdersRemoveLinearLoop](proofs/cyclic-orders/OrdersRemoveLinearLoop.lean) and [OrdersRemoveTotal](proofs/cyclic-orders/OrdersRemoveTotal.lean) bound the density and error costs through the three stages. The density bounds precede the lattice and metric choices. A common prime threshold suffices for all six affine applications. Coarse reconstruction, the return of the pair coefficients and the analytic reductions still require further theorems.

### The coarse residual and its common generator list

[OrdersResidueFifth](proofs/cyclic-orders/OrdersResidueFifth.lean) selects one coarse function on a popular subset, alongside the same three scaled coefficients. The representatives in [OrdersResiduePath](proofs/cyclic-orders/OrdersResiduePath.lean) give a three-step path through marked triples. The logarithm of the resulting alphabet size is quadratic in the input bit budget. The count is independent of the modulus.

[OrdersResidueReturn](proofs/cyclic-orders/OrdersResidueReturn.lean) gives one generator list in the projected group for all internal line discrepancies, up to a bounded error in the connected part. Only the integer coarse coordinates multiply the integral hidden discrepancies. Passing back from the quotient, sharpening the coefficient and residual descriptions, and obtaining the analytic restart require later steps.

### Integer fourth differences of the coarse term

[OrdersCornerWordFifth](proofs/cyclic-orders/OrdersCornerWordFifth.lean) gives one real coarse scalar per label. Every internal four-term line discrepancy and the fourth differences on a popular family of internal additive cubes in the product of three prime cycles lie in one integral progression. The same set retains the three scaled coefficients. [OrdersCornerWordPresent](proofs/cyclic-orders/OrdersCornerWordPresent.lean) obtains a universal integer expression from the Boolean grid in a quotient of the free abelian group. [OrdersCornerWordRead](proofs/cyclic-orders/OrdersCornerWordRead.lean) recovers an actual integer word by centering once per value and applying the covering bound for the original period space. This controls fourth differences. A sharp progression for the values and the return for the scaled pairs are separate steps.

### Extracting one integer progression from a growth estimate

[OrdersWordRankAbsolute](proofs/cyclic-orders/OrdersWordRankAbsolute.lean) proves the last counting step of the bounded alphabet argument. If all sums of at most `2^(2*n)` elements of an allowed set use at most `2^(n*k)` values, and `k+1 ≤ 2^n`, then a popular real table landing in the set after one positive scaling is captured at rank at most `k`, with side `2^n` and an additional `n` bits of density loss. The signed word depends only on the scalar value. The estimate for the number of sums is an explicit input.

### Reducing the coarse table to a bounded product of cyclic groups

[OrdersWindowFifth](proofs/cyclic-orders/OrdersWindowFifth.lean) restricts the real coarse term to three cycles, each with order twice the alphabet budget. The exact signed arithmetic of each internal coordinate line survives with the same generators. On the mesh of three independent affine progressions only pairs sharing a coordinate are exceptional. [OrdersWindowUniversal](proofs/cyclic-orders/OrdersWindowUniversal.lean) removes labels whose empirical mass is excessive. Every later selection of values transfers back through this one fixed restriction, even when chosen using the sampled table. No two different sample domains need to be compared. The input to the subsequent arithmetic step has logarithmic group order quadratic in the initial bit budget.

### The remaining count for the coarse values

[OrdersGainBound](proofs/cyclic-orders/OrdersGainBound.lean) specifies the relative count `Gain.Tables C n` on the bounded product. [OrdersGainFifth](proofs/cyclic-orders/OrdersGainFifth.lean) proves that a uniform count for all large `n` would give an integral word of rank at most a constant times `t^(3*b)` with side and density costs linear in `t^b`. All three scaled pair fits are kept on the same domain. This implication requires the table estimate. The sampling and fourth-difference results above are independent of that estimate.

### Total extension on the bounded product

[OrdersTotalFifth](proofs/cyclic-orders/OrdersTotalFifth.lean) extends the sampled scalar table to a total ordered chain. The extension agrees exactly on a popular set, uses only bounded sums of the original labels and keeps the same progression for line discrepancies on that set. [OrdersTotalSample](proofs/cyclic-orders/OrdersTotalSample.lean) allows any later choice of labels on this agreement set to transfer back to the original prime. This step is independent of the relative counting hypothesis.

### Removing ordered tags from the bounded table

[OrdersSpreadStep](proofs/cyclic-orders/OrdersSpreadStep.lean) fixes one alternative in the leading tag, uses the lower arity bound on the frozen slice and restores the other coordinates. The length of the sums being counted is unchanged. [OrdersSpreadTables](proofs/cyclic-orders/OrdersSpreadTables.lean) reduces the remaining table bound to `Spread.Compact` for total chains of arities one through three, allowing a final ordered error. The compression assumption on those chains remains explicit.

### Counting for a one-variable chain

[OrdersWalkBoundOne](proofs/cyclic-orders/OrdersWalkBoundOne.lean) proves `Walks.compact_one` for every allowed cyclic input. At the longer walk scale the entropy of the small cyclic group itself fits under the packing budget. [OrdersWalkBoundPack](proofs/cyclic-orders/OrdersWalkBoundPack.lean) uses the zero projection in the final packing, while the original horizontal coordinate still controls the translation estimates. The new generator count is quadratic. The previous cubic list is used once, with linear bit cost. `Walks.compact_remaining` leaves the total chain estimates in arities two and three as explicit inputs.

### Independent intersections at the wider ranks

[OrdersWideIntersection](proofs/cyclic-orders/OrdersWideIntersection.lean) allows private rank up to a cubic and shared rank up to a fourth power of the bit budget. The rank enlargement and the bit budget can be chosen separately. [OrdersWidePrivate](proofs/cyclic-orders/OrdersWidePrivate.lean) specializes this to the one-variable descriptions, keeping private columns separate from shared errors. With nine independent rows, one common list of cubic rank covers all intersections of signed word values after removing a single tag per row. The words and old error vectors may depend on the sampled tuple.

### First word comparison for an ordered pair

[OrdersStackPair](proofs/cyclic-orders/OrdersStackPair.lean) applies the common intersection to the actual two-variable chain. On one popular subset it fixes nine row sums and nine prototypes. A signed word with matched endpoint labels that is small on all the fixed tests has its live value in one integral box of cubic rank. The labels and tested words may depend on the input. Their label count and the retained density have uniform exponents independent of the requested word length. Comparison between three different live inputs requires a further argument.

### Second word comparison for an ordered pair

[OrdersReplicasPair](proofs/cyclic-orders/OrdersReplicasPair.lean) compares three signed words on a popular set of triples. The selected additive defect prototypes are fixed. When the words pass the individual tags and agree on the fixed tests up to the original error progression, the three outputs sum to an integer word of cubic rank in a list depending only on the sum of the three row indices. [OrdersReplicasBuild](proofs/cyclic-orders/OrdersReplicasBuild.lean) chooses common zero-sum shifts and reference points after the independent intersection at each total. The comparison retains the errors on both the original and new generators. Further arithmetic is required to turn the comparison into a description of all rows.

### Prime restriction and radix coordinates for one cyclic row

[OrdersClockReadPrime](proofs/cyclic-orders/OrdersClockReadPrime.lean) repeats a cyclic row with a short defect list on a sufficiently large prime cycle. Keeping the carry bit in [OrdersClockReadQuad](proofs/cyclic-orders/OrdersClockReadQuad.lean) makes the comparison exact at equal totals. The mixed lift then restricts to a translate of one complete block with a single fixed shift on the original cyclic domain. [OrdersClockReadBase](proofs/cyclic-orders/OrdersClockReadBase.lean) represents the small cycle index with a regular linear number of integer digits when its logarithmic size is quadratic. [OrdersClockReadReadout](proofs/cyclic-orders/OrdersClockReadReadout.lean) recovers each character with those digits and an additional bounded integer.

### A regular integer tuple on the original cycle

[OrdersClockCodeScale](proofs/cyclic-orders/OrdersClockCodeScale.lean) gives a uniform affine readout on a popular subset of the small cyclic group. It uses linearly many bounded integer coordinates with a joint defect bound on the entire group. [OrdersClockCodeError](proofs/cyclic-orders/OrdersClockCodeError.lean) counts the error digits jointly using both the prime-cycle defect and the radix defect. [OrdersClockCodeCenter](proofs/cyclic-orders/OrdersClockCodeCenter.lean) centers each readout column separately and recovers the resulting error as a literal integer word on the original list.

### Joint integer measurement of the fixed rows

[OrdersClockFitAll](proofs/cyclic-orders/OrdersClockFitAll.lean) transfers the local formula to the entire small cycle with an additional finite list of corrections. [OrdersClockTestArray](proofs/cyclic-orders/OrdersClockTestArray.lean) places any fixed number of such rows under one positive multiplier and one regular integer tuple. On differences of matching tags, every signed word annihilating this tuple has its scaled output in the original progression with a linear bit allowance plus the logarithm of the word length.

[OrdersClockTestUse](proofs/cyclic-orders/OrdersClockTestUse.lean) supplies both word comparisons on an ordered pair. The dimension and bit bounds of the measurement are chosen before the tested word length. The sum of three scaled outputs for matching measurements lies in a progression of cubic rank determined by the total. The remaining task is to reconstruct a formula for the live rows from these tests.

### Bounded integer axes on the sampled cyclic group

[OrdersMeetPair](proofs/cyclic-orders/OrdersMeetPair.lean) obtains a popular three-term equation for the first row readouts of every ordered two-variable table at the stated rank and side bounds. The same integer test tuple supplies the three comparisons. The joint event in [OrdersMeetCorner](proofs/cyclic-orders/OrdersMeetCorner.lean) uses only regularity and the integer input to the anchor theorem, so composite cyclic moduli are allowed. Every axis has polynomial length. The costs of the axes are fixed before the comparison length.

### One retained reference row

[OrdersStencilRows](proofs/cyclic-orders/OrdersStencilRows.lean) uses a single reference row for every retained first input. The bounded axis coefficients let the argument combine unit splits directly, as proved in [OrdersStencilEdge](proofs/cyclic-orders/OrdersStencilEdge.lean). The mixed energy supplies a total vector model with literal agreement. Vector packing then costs a quadratic number of new vectors. Flattening their entries costs cubic rank, and the old scalar error list is charged once.

### The two-variable count

[OrdersReturnTwoBox](proofs/cyclic-orders/OrdersReturnTwoBox.lean) proves `Joint.ReturnTwo.compact_two`. Given a two-variable ordered chain on the bounded cyclic domain with the prescribed cubic-rank error list, it supplies one ordered tag and one integral progression of cubic rank for the entire residual table. Both the tag cost and the logarithm of each side are linear. [OrdersReturnTwoRestore](proofs/cyclic-orders/OrdersReturnTwoRestore.lean) restores all rows by canceling the same reference at two retained indices. [OrdersReturnTwoFinal](proofs/cyclic-orders/OrdersReturnTwoFinal.lean) reduces the remaining scalar estimate to the three-variable ordered chain.

### Simultaneous vector readout on small cycles

[OrdersRelayVector](proofs/cyclic-orders/OrdersRelayVector.lean) measures vector rows with a single integer multiplier and shared labels. [OrdersRelayInverse](proofs/cyclic-orders/OrdersRelayInverse.lean) uses an additive left inverse on the finite list of inputs and coordinate generators. Each output coordinate retains its original scalar error list. The entries of the new vector columns occupy a single additional scalar list whose length is bounded by a constant times the input bits times the number of coordinates.

### A common first comparison for vector rows

[OrdersBatchFirst](proofs/cyclic-orders/OrdersBatchFirst.lean) fixes the row budget before the length of a word is specified. All output coordinates share the chosen rows, the tags and the progression. The rank is bounded by a constant times `1+d+v*n^2`, where `d` is the original rank and `v` is the number of output coordinates. [OrdersBatchFirstFreeze](proofs/cyclic-orders/OrdersBatchFirstFreeze.lean) takes all partners in the same multiplier class before fixing the sums, so the only effect of the restriction is a fixed power of its density.

### The simultaneous three-word estimate

[OrdersCoherentSecond](proofs/cyclic-orders/OrdersCoherentSecond.lean) uses common row tags, one set of triples, and one progression at each total for all scalar outputs. The rank bound is linear in the original rank plus the number of outputs times the square of the scale. The frozen reference identities hold separately at each coordinate and the intersection is chosen before specifying that coordinate.

### A joint integer measurement for vector comparisons

[OrdersCommonTestTests](proofs/cyclic-orders/OrdersCommonTestTests.lean) makes both word comparisons at the same joint integer measurement for the fixed stack of rows. Multipliers and tags are shared across the output coordinates. The three-role event and the lists at each total are chosen independently of the coordinate tested.

### Shared surfaces on the bounded cyclic group

[OrdersGroupsJoint](proofs/cyclic-orders/OrdersGroupsJoint.lean) selects one family of bounded axes and anchors for all scalar components. [OrdersGroupsModel](proofs/cyclic-orders/OrdersGroupsModel.lean) obtains one vector of heights and a total model agreeing on a common subset, with one shared list for all height errors.

### Joint reduction of all heights

[OrdersHeightsSelection](proofs/cyclic-orders/OrdersHeightsSelection.lean) obtains differences of retained rows on one common subset with one partition per row shared by every output coordinate. The generator rank, including the original entries, is at most a constant times one plus the initial rank plus the output dimension times the square of the scale. The constants are uniform in the cyclic modulus.

### Simultaneous ordered two-variable compression

[OrdersPairVectorBox](proofs/cyclic-orders/OrdersPairVectorBox.lean) returns one vector-valued ordered tag for a complete two-variable chain on a bounded cyclic group. Every scalar component of every residual value has an integer expansion in the same progression, with rank at most H(1+d+v n²) for input rank d and v outputs, and coefficients bounded by 2^(M n). The constants depend only on the fixed bound for v/n and d/n³.

### Terminal transposition with a common suffix tag

[OrdersBottomAxesApply](proofs/cyclic-orders/OrdersBottomAxesApply.lean) evaluates a two-variable joint coefficient chain on every bounded family of integer words with no dependence on the size of the family. [OrdersBottomAxesCompare](proofs/cyclic-orders/OrdersBottomAxesCompare.lean) subtracts a single row to cancel the leading tag on a popular part of any prescribed set. The remaining suffix tag is simultaneous over every input of the word family.

### Two word comparisons with a variable number of partners

[OrdersFixedWordsFirst](proofs/cyclic-orders/OrdersFixedWordsFirst.lean) and [OrdersFixedWordsSecond](proofs/cyclic-orders/OrdersFixedWordsSecond.lean) freeze all shifts, references and comparison lists before any numerical word values are chosen. [OrdersFixedWordsPayment](proofs/cyclic-orders/OrdersFixedWordsPayment.lean) accepts three arbitrary observations subject to the requested scalar defect bounds, private progression bounds and agreement on the fixed stack.

### Finite unary conditions with a separate length budget

[OrdersWordQueriesPrepare](proofs/cyclic-orders/OrdersWordQueriesPrepare.lean) takes an arbitrary fixed b ≥ 1, 2 ≤ t ≤ n ≤ t^b. With 1+8b partners in each comparison the individual ranks are bounded by a constant times 1+d+r t for shared rank d and private rank r. [OrdersWordQueriesRequests](proofs/cyclic-orders/OrdersWordQueriesRequests.lean) restricts each observation to a bounded set of unary requirements and allows private bounds only from the chosen domain.

## Three-variable comparisons

### One remaining suffix in the scalar tests

[OrdersMixedWordsPrivate](proofs/cyclic-orders/OrdersMixedWordsPrivate.lean) takes the joint coefficient tuple of each row and freezes a shared multiplier. [OrdersMixedWordsValid](proofs/cyclic-orders/OrdersMixedWordsValid.lean) proves the private and defect bounds for any signed word after differencing two suffix inputs carrying the same suffix label. The partitions are chosen before the word length.

### Joint tests for the mixed table

[OrdersMixedConcatMatch](proofs/cyclic-orders/OrdersMixedConcatMatch.lean) reads the fixed stack in one bounded integer array. Equal word measurements force exact stack agreement for every pair of suffix inputs. [OrdersMixedConcatNames](proofs/cyclic-orders/OrdersMixedConcatNames.lean) collects the unary requests in two partitions for each role, chosen before fixing any horizontal word or suffix difference.

### Three-role estimates with a conditional suffix

[OrdersMixedClosureBuild](proofs/cyclic-orders/OrdersMixedClosureBuild.lean) chooses the horizontal tag budget in advance of the requested word length. It gives a common triple event and rank O(n³) generators for each total. Its word test is simultaneous over suffix differences with three matching suffix labels.

### Fixed splits for the mixed table

[OrdersMixedGuideRead](proofs/cyclic-orders/OrdersMixedGuideRead.lean) reconstructs bounded integer coefficients relative to a representative of the input tag. One fixed pair of signed words at each axis is used for every suffix. [OrdersMixedGuideRectangle](proofs/cyclic-orders/OrdersMixedGuideRectangle.lean) proves the common three-role estimate whenever the two suffix inputs satisfy the local matching conditions.

### Mixed rectangle estimates

[OrdersMixedGateQuad](proofs/cyclic-orders/OrdersMixedGateQuad.lean) intersects all suffix conditions at a rectangle and then at an additive quadruple of rows. Neither label budget depends on the number of axis coordinates, and the same four lists work for every suffix difference.

### Extension in the suffix metric

[OrdersMixedHeightsRows](proofs/cyclic-orders/OrdersMixedHeightsRows.lean) controls all axis heights simultaneously as a vector of functions of the suffix. [OrdersMixedHeightsExtend](proofs/cyclic-orders/OrdersMixedHeightsExtend.lean) gives an ordered chain of length two that agrees with these rows at every suffix and axis on the same popular subset.

### Comparison of the mixed rows

[OrdersMixedProjectOutput](proofs/cyclic-orders/OrdersMixedProjectOutput.lean) tests every difference of horizontal inputs against the coefficient chain. After cancelling its leading tag on a popular set, all row differences against a common reference have bounded rectangle differences on the same list. [OrdersMixedProjectRanks](proofs/cyclic-orders/OrdersMixedProjectRanks.lean) allows the input and the test generators to have independent dimensions.

### Restoration of all mixed rows

[OrdersMixedRestoreUnpack](proofs/cyclic-orders/OrdersMixedRestoreUnpack.lean) recovers every first index by subtracting two old defects. The reference cancels, and the residual is the sum of a term indexed by the input label, a term indexed by the suffix label, and an element of one scalar progression.

### Mixed three-variable table

[OrdersMixedReturnFinal](proofs/cyclic-orders/OrdersMixedReturnFinal.lean) proves the full mixed case with one prefix, one horizontal input and one suffix on the same bounded cyclic group. At fixed input rank constant the progression has cubic rank, both partitions and the first list have linear bit cost, and the conclusion holds on every input. The horizontal digit representation and the joint suffix palette are assumptions of the mixed case.

### Private scalar rows for the three-variable chain

[OrdersTripletBoard](proofs/cyclic-orders/OrdersTripletBoard.lean) exposes the two levels of ordered labels at each first-coordinate defect and at each individual slice. The private rank is linear in the original rank plus the square of the scale.

### One comparison on several prefixes

[OrdersTripletReadGroup](proofs/cyclic-orders/OrdersTripletReadGroup.lean) combines all first-label collisions and horizontal labels for the finite conditions in any one role. Its scalar test remains valid on sums of horizontal words at several active prefixes, with repetitions allowed.

### Frozen three-role comparisons across prefixes

[OrdersTripletKeysPayment](proofs/cyclic-orders/OrdersTripletKeysPayment.lean) keeps the shift samples and first-variable requests fixed over an entire list of prefixes. The stack difference hypothesis involves only the original error generators before either intersection.

### Measuring several frozen rows at one prefix

[OrdersTripletViewScale](proofs/cyclic-orders/OrdersTripletViewScale.lean) gives a joint integer measurement and matching bound for every prefix difference. The measured block includes all actual frozen rows and their prototypes. Its multiplier and label budget do not depend on the requested word length.

### A common test at a fixed prefix

[OrdersTripletLocal](proofs/cyclic-orders/OrdersTripletLocal.lean) applies the several-prefix estimate at a single prefix, with exactly the same partitions and generator lists that are used in the joint estimate.

### Common prefix for the three-role event

[OrdersTripletPrefixSpace](proofs/cyclic-orders/OrdersTripletPrefixSpace.lean) fixes a common reference prefix and retains a popular family of prefixes at which the triple event has large conditional density. Its two label budgets are independent of the requested word length.

### Uniform prefix preparation

[OrdersTripletDataChoose](proofs/cyclic-orders/OrdersTripletDataChoose.lean) freezes all comparison data and a common reference prefix. For 2 ≤ t ≤ n ≤ t^b the input condition d t ≤ A n³ bounds the two comparison ranks by a constant times n³. The requested word precision is chosen after the label costs.

### Four common totals for the prefix family

[OrdersTripletChartFreeze](proofs/cyclic-orders/OrdersTripletChartFreeze.lean) selects the measured charts at active prefixes and freezes both positive multipliers. The simultaneous rectangle change of variables keeps both free base labels.

### Axis budgets and fixed partners

[OrdersTripletAxisSide](proofs/cyclic-orders/OrdersTripletAxisSide.lean) increases the allowable bit cost after a density restriction. The axes and partner functions remain fixed when the surface is recovered.

### Prefix surfaces and models

[OrdersTripletBaseHeight](proofs/cyclic-orders/OrdersTripletBaseHeight.lean) uses one common list to construct the vector of axis heights and one suffix model per retained prefix. Its exact agreement set includes every axis and the same fixed reference functions.

### Comparing the actual prefix models

[OrdersTripletSplitActive](proofs/cyclic-orders/OrdersTripletSplitActive.lean) obtains the two signed words at every retained pair. The shift and the partner labels are independent of the prefix, and the same pair supports the pointwise comparison against the old row.

### Exact word evaluations at retained prefixes

[OrdersTripletBillsActual](proofs/cyclic-orders/OrdersTripletBillsActual.lean) represents each modeled input difference by two signed words at the fixed partner triple. For both parts of the reference stack their gap from the common multiple of the input edge lies in the original progression.

### Compatibility across prefixes

[OrdersTripletSumTest](proofs/cyclic-orders/OrdersTripletSumTest.lean) evaluates a signed list of modeled differences on the single partner triple. Agreement on the original stack is sufficient for an expansion on one common list.

### A first-label collision at four prefixes

[OrdersTripletOldStack](proofs/cyclic-orders/OrdersTripletOldStack.lean) produces a joint label covering every fixed entry of the old stack. It controls the signed sum of centered values even for coincident arguments, on one horizontal partition independent of the retained first label.

### Agreement on common first indices

[OrdersTripletFiberValue](proofs/cyclic-orders/OrdersTripletFiberValue.lean) applies the signed estimate to four actual prefix models at a common first index. The horizontal partition is independent of that index.

### Stability of the measured rows

[OrdersTripletLeafBounds](proofs/cyclic-orders/OrdersTripletLeafBounds.lean) keeps one joint suffix palette under the signed row combinations and widening of the label budget.

### Extending the suffix label

[OrdersTripletPromoteMetric](proofs/cyclic-orders/OrdersTripletPromoteMetric.lean) subtracts a representative of the common horizontal label before extending the suffix error. The two labels are recovered simultaneously over all horizontal inputs.

### Promoting common partial agreements

[OrdersTripletExtendTransfer](proofs/cyclic-orders/OrdersTripletExtendTransfer.lean) simultaneously extends a family of measured rows in one more prefix. An additive quadruple has to pass a joint comparison only on a common set of suffix inputs. The conclusion supplies actual prototype rows and two independently chosen labels for the errors.

### Complete transposition into the mixed case

[OrdersTripletJointTransfer](proofs/cyclic-orders/OrdersTripletJointTransfer.lean) constructs a total mixed family retaining the specified coefficient model simultaneously over all horizontal arguments on a popular set of prefix and first-variable pairs.

### Cancelling the suffix tag

[OrdersTripletLastFreeze](proofs/cyclic-orders/OrdersTripletLastFreeze.lean) fixes the prototype before colliding the suffix label, gaining one reference and a common horizontal function for each retained row. Only the common real generators are divided.

### Restoring both ordered variables

[OrdersTripletGlueExtend](proofs/cyclic-orders/OrdersTripletGlueExtend.lean) applies the common-reference extension twice. The two inputs are the initial progression and the common list for differences on the retained pairs. Both enter the global progression exactly once.

### Three-variable compression

[OrdersTripletCloseThree](proofs/cyclic-orders/OrdersTripletCloseThree.lean) proves complete ordered compression for scalar three-variable chains on any nonzero cyclic group of size at most 2^(n²+1). For fixed b,A ≥ 1 it requires 2 ≤ t ≤ n ≤ t^b and old rank d satisfying d t ≤ A n³. Every residual has an expansion in one progression of cubic rank with linear bit cost, after subtracting a single ordered tag.

## Noise and scaled slopes

### Removing all three levels of labels

[OrdersMeetChainThree](proofs/cyclic-orders/OrdersMeetChainThree.lean) gives a common sum-count bound on a popular part of a partial three-variable table satisfying the hereditary line estimate. The size hypothesis on the initial scalar list is d t ≤ n³.

### The three-variable count at the required scale

[OrdersMeetChainWidth](proofs/cyclic-orders/OrdersMeetChainWidth.lean) supplies the partial table estimate when d t ≤ n³ and verifies that this condition holds for the lists entering the fifth-norm proof at exponent b ≥ 3.

### Fifth-norm integer word

[OrdersMeetChainFifth](proofs/cyclic-orders/OrdersMeetChainFifth.lean) obtains the coarse integer word for an actual fifth-norm packet at exponent b ≥ 3, using the three-variable bound with its explicit rank parameter. The statement keeps the active frequencies and the simultaneous error and agreement bounds.

### Ordered extension of the corrected pair

[OrdersScaledPairRestrict](proofs/cyclic-orders/OrdersScaledPairRestrict.lean) converts the two directional estimates of a chosen pair column into an ordered pair model. A later restriction of the pair retains a quantitative pullback to the original triple. The target group may have periods and the metric may take infinite distances.

### Affine lifts for the individual rows

[OrdersScaledPeriodChart](proofs/cyclic-orders/OrdersScaledPeriodChart.lean) takes rows with additive defects near a common finite list in the scaled metric. It finds a real affine lift on a popular set, with an integer multiplier, for any surjective real additive cover of the target. No dimension bound on the cover is used.

### Global rows with periods

[OrdersScaledGlobalRows](proofs/cyclic-orders/OrdersScaledGlobalRows.lean) extends the affine description to each entire row up to a short label. The constant and the lower bound on the prime are chosen before the group and cover.

### Private word bounds for the pair

[OrdersScaledPrivateWord](proofs/cyclic-orders/OrdersScaledPrivateWord.lean) charges every horizontally cancelling word on a row to the integer progression of its columns with an added metric error. The original additive target group may have torsion.

### Comparison relative to an initial noise

[OrdersNoiseRelativeIterate](proofs/cyclic-orders/OrdersNoiseRelativeIterate.lean) performs the finite intersection argument relative to a common background law. It controls every law on the entire surviving intersection. The entropy of the initial error law does not enter the potential budget.

### Initial law with common errors

[OrdersNoiseInputSeed](proofs/cyclic-orders/OrdersNoiseInputSeed.lean) constructs the common and private noise laws by one relative greedy argument for each. All powers of the common noise have the required entropy bound relative to the initial law.

### Testing different successful intersections

[OrdersNoiseTestSums](proofs/cyclic-orders/OrdersNoiseTestSums.lean) compares independent coefficient choices attached to different surviving tuples. The information in the sum above the corresponding power of the initial law is bounded by the common budget plus the sum of individual costs.

### Bounds by code enlargement

[OrdersNoiseFoldWidth](proofs/cyclic-orders/OrdersNoiseFoldWidth.lean) bounds the information in a translation by its change in input alphabet when each separate translation can be recorded injectively. The output map may be many-to-one.

### Bounded noise for an arbitrary finite shift alphabet

[OrdersNoiseShiftReach](proofs/cyclic-orders/OrdersNoiseShiftReach.lean) constructs the folded noise and proves its information bound by simultaneous control of the coefficient translations and the integer carries.

### Amplitude and information of the initial noise

[OrdersNoiseRadiusError](proofs/cyclic-orders/OrdersNoiseRadiusError.lean) sets the radii so the information bound is below the masking threshold. Its physical displacement bound does not depend on the number of distinct error shifts.

### Short relations from entropy

[OrdersNoiseSumRelations](proofs/cyclic-orders/OrdersNoiseSumRelations.lean) uses one reference input per observed output to bound the ambiguity of the uniform coefficient box. With the entropy increment bound for independent summands, this forces many short relations whose evaluations are differences of noise samples. Each summand may be certified by a different intersection.

### Counting on typical intersections

[OrdersNoiseTestMask](proofs/cyclic-orders/OrdersNoiseTestMask.lean) proves the short relation count for one set containing the entire tested intersection on at least 99 percent of the tuples. The count holds at every allowed word length and alphabet size.

### Arbitrary abelian groups

[OrdersNoisePullSubgroup](proofs/cyclic-orders/OrdersNoisePullSubgroup.lean) transfers the counting theorem from a finite quotient which separates all the required sums. The ambient additive group may have arbitrary periods and need not be finitely generated.

### From noise sums to genuine metric errors

[OrdersNoiseBoundPoints](proofs/cyclic-orders/OrdersNoiseBoundPoints.lean) chooses one lift per tested point and label and turns each collision into a short error vector in the original real space. No bound on the kernel of the additive map is required.

### Metric relation counts at dyadic scales

[OrdersNoiseScaleTypical](proofs/cyclic-orders/OrdersNoiseScaleTypical.lean) gives the uniform short relation count with cost at most a constant times n(1 + e + dt) and radius at most 2^(Cn). Only the comparison exponent b enters the number 8b+1 of independent labels.

### Signed spanning list and short relations

[OrdersNoiseFreeList](proofs/cyclic-orders/OrdersNoiseFreeList.lean) gives a single signed generating list for the typical intersections up to the dyadic error radius. Its length is at most twice the entropy budget. Its coefficient box contains at least 2^(nk − 3J) distinct near-relations when the length is k and the budget is J.

### Simultaneous rounding

[OrdersCoupledRecover](proofs/cyclic-orders/OrdersCoupledRecover.lean) keeps the real error together with its integer coefficients. Rounding both components in one independent family gives a bounded representative without a lower bound on the periods.

### One multiplier for metric representations

[OrdersCoupledOrder](proofs/cyclic-orders/OrdersCoupledOrder.lean) gives one common denominator after bounding the local denominators on all short sums. The identity is recovered in the original group with an explicit real error.

### Counting disjoint translates of near-relations

[OrdersCoupledRank](proofs/cyclic-orders/OrdersCoupledRank.lean) packs translates in the integer coefficient box. Maximality of the separated family gives every short sum a representation with local denominator bounded by the separation alphabet.

### Compression in the original group

[OrdersCoupledCompress](proofs/cyclic-orders/OrdersCoupledCompress.lean) turns a sufficiently large coefficient patch into a common short progression with one integer multiplier and a lifted error. Its generators are sums of the original list.

### A common progression for whole metric intersections

[OrdersCoupledIntersection](proofs/cyclic-orders/OrdersCoupledIntersection.lean) proves `Joint.Coupled.intersection` in an arbitrary additive abelian group, with an arbitrary additive error map from a real coordinate space. For 1+8b independent labels, a fixed multiplier between 1 and 2^n and a fixed list of at most C(1 + e + dt) generators work for all points of the intersection on at least 99 percent of the tuples. The error radius and coefficient bound are both 2^(Cn).

### Sampling the metric intersections

[OrdersScaledTestInitial](proofs/cyclic-orders/OrdersScaledTestInitial.lean) freezes partners and defect tags within a prescribed subfamily. [OrdersScaledTestTotals](proofs/cyclic-orders/OrdersScaledTestTotals.lean) keeps one common multiplier on all replicas with the same total, even if it varies between totals.

### Private rows and prototypes

[OrdersScaledRowsFit](proofs/cyclic-orders/OrdersScaledRowsFit.lean) supplies a uniform ambient dimension on all original rows and all defect prototypes. [OrdersScaledRowsFreeze](proofs/cyclic-orders/OrdersScaledRowsFreeze.lean) fixes a common denominator on a positive-density subfamily whose agreement fibres remain large.

### Clock for the fixed lists

[OrdersScaledClockStack](proofs/cyclic-orders/OrdersScaledClockStack.lean) appends a clock and stable predictor to a family of private character lifts. Every zero word has zero horizontal value and vanishes in every original list.

### Words on scaled rows

[OrdersScaledWordPartner](proofs/cyclic-orders/OrdersScaledWordPartner.lean) proves that a zero word kills a fixed row up to metric error and that a horizontally cancelling word on a partner has a bounded private readout. Both estimates allow every multiple of the individual denominator within the chosen budget.

### One comparison with a fixed sum

[OrdersScaledCompareOne](proofs/cyclic-orders/OrdersScaledCompareOne.lean) proves the private box assertion after clearing the denominators. [OrdersScaledCompareProduct](proofs/cyclic-orders/OrdersScaledCompareProduct.lean) bounds the common denominator independently of the choices of partners and prototypes.

### First metric word test

[OrdersScaledFirstUniform](proofs/cyclic-orders/OrdersScaledFirstUniform.lean) selects a stable clock with a fixed tag alphabet and a common progression of rank at most K(1 + jt), where j is the private row dimension and t is the enlargement. A single multiplier works simultaneously for all matching zero words within the given length bound.

### First comparison from the scaled pair

[OrdersScaledSourceChain](proofs/cyclic-orders/OrdersScaledSourceChain.lean) derives the first simultaneous word comparison from the ordered two-dimensional chain and a prescribed set of agreement. [OrdersScaledSourceChosen](proofs/cyclic-orders/OrdersScaledSourceChosen.lean) starts with the original triple set and the chosen scaled pair. All retained rows have popular agreement fibres. The lift, tag and denominator budgets are fixed before the maximum word length.

### Removing a private tag

[OrdersScaledRawJoin](proofs/cyclic-orders/OrdersScaledRawJoin.lean) leaves the metric error inside the row. On tag-matching words the resulting row gives an exact identity. On horizontally null words it gives a bounded coefficient readout with lifted error.

### Reference words for the second comparison

[OrdersScaledTripleFibre](proofs/cyclic-orders/OrdersScaledTripleFibre.lean) finds an auxiliary word matching all private and defect tags, with arbitrary prescribed horizontal value. Equal totals and palette labels make the prototypes cancel.

### Six-list word bound

[OrdersScaledSixAbsolute](proofs/cyclic-orders/OrdersScaledSixAbsolute.lean) allows an arbitrary reference word of the same horizontal value and three independently chosen input words. Only the live private tags have to match. The common word chosen by the fibre argument cancels all remaining terms up to lifted metric error.

### Changing the three arguments on a common shift

[OrdersScaledShiftMove](proofs/cyclic-orders/OrdersScaledShiftMove.lean) pays for all three changes of word with one common progression. The cancellation uses a frozen base triple and two palette labels, with an explicit allowance for metric errors.

### Simultaneous replica tags

[OrdersScaledReplicaCombine](proofs/cyclic-orders/OrdersScaledReplicaCombine.lean) supplies one unary tag per position which enforces all shifted and base comparisons at once. Its alphabet size is independent of the permitted word length.

### A common value for the second comparison

[OrdersScaledPassAll](proofs/cyclic-orders/OrdersScaledPassAll.lean) combines each replica's private six lists with the first common box. The multiplier of the given total is applied to the same unshifted value in every test.

### Choosing the replica family

[OrdersScaledFixRun](proofs/cyclic-orders/OrdersScaledFixRun.lean) chooses one palette class of triples, a reference triple for each total and a common base for the zero-sum shifts. Once sampled, the same choices work for all tested words.

### The second test at a fixed total

[OrdersScaledNextTest](proofs/cyclic-orders/OrdersScaledNextTest.lean) retains three unary tags, an unrestricted reference word, and one multiplier and progression for each total. [OrdersScaledNextCapacity](proofs/cyclic-orders/OrdersScaledNextCapacity.lean) bounds the second application of the intersection estimate by the first rank plus six private lists.

### The second word test from the retained source

[OrdersScaledFullParameters](proofs/cyclic-orders/OrdersScaledFullParameters.lean) applies the sampling theorem to the retained source for any allowed word length. The trigger for horizontal cancellation uses the first clock, and each total keeps its own list.

### Both metric comparisons for the original pair

[OrdersScaledBothWord](proofs/cyclic-orders/OrdersScaledBothWord.lean) derives the two comparisons together on the retained triple set. The reference word has no tag restriction. [OrdersScaledBothSizes](proofs/cyclic-orders/OrdersScaledBothSizes.lean) bounds the event, unary tag costs and combined rank.

### Short and long directions on the metric triple test

[OrdersScaledGridPrepare](proofs/cyclic-orders/OrdersScaledGridPrepare.lean) gives a single positive-density event with a common axis family. Every multiple through each axis length splits into two valid words for each role in the rectangle. The input is the actual metric test, with no bound on the lengths of the short axes.

## Reconstruction and the fifth-order arithmetic statement

### Signed reconstruction in an arbitrary abelian group

[OrdersMetricWordUnary](proofs/cyclic-orders/OrdersMetricWordUnary.lean) treats interval values using a common integral progression and a metric error. [OrdersMetricWordJoint](proofs/cyclic-orders/OrdersMetricWordJoint.lean) evaluates signed differences with one argument per axis and proves their simultaneous three-role identity.

### Opposite-corner comparisons

[OrdersMetricWordLeg](proofs/cyclic-orders/OrdersMetricWordLeg.lean) compares the live partners with the chosen ones. The only totals used are the base and the corresponding shift, so both opposite tests use the same reference.

### Clearing four denominators

[OrdersMetricWordLaw](proofs/cyclic-orders/OrdersMetricWordLaw.lean) combines the per-total estimates for any four prescribed totals. One multiplier and one list of at most four times the original rank work for every matching word.

### From rectangles to a family of one-variable identities

[OrdersMetricWordSurface](proofs/cyclic-orders/OrdersMetricWordSurface.lean) freezes a popular two-parameter event. The same fixed multiplier and list of at most four times the per-total rank give all the axis identities. Every retained first coordinate belongs to the original set of good rows.

### Mixed identities on the original triple domain

[OrdersMetricWordTriples](proofs/cyclic-orders/OrdersMetricWordTriples.lean) constructs the mixed family from the retained scaled pair. It keeps the original rows, their agreement fibres, the stable clock and the axis decomposition. Each axis can be tested through its entire permitted integer range on the same positive-density event.

### Removing short periods

[OrdersMetricGapCut](proofs/cyclic-orders/OrdersMetricGapCut.lean) removes the short periods of an arbitrary additive error map. A lifted bound in the quotient costs at most the dimension times the cutoff on return.

### The second group extension

[OrdersMetricExtendErrors](proofs/cyclic-orders/OrdersMetricExtendErrors.lean) embeds the original group and turns every controlled word into a metric error on a real product. [OrdersMetricExtendRead](proofs/cyclic-orders/OrdersMetricExtendRead.lean) recovers the original lifted error and all integer congruences from one equality in this extension.

### Interpolating the entire axis

[OrdersMetricLiftDivide](proofs/cyclic-orders/OrdersMetricLiftDivide.lean) interpolates each unary function on its entire integer interval and bounds the error in every slope quadruple by a constant divided by that axis length.

### Simultaneous scaled slopes

[OrdersMetricLiftScale](proofs/cyclic-orders/OrdersMetricLiftScale.lean) puts every direction into one scaled error tuple. The number of good quadruples is independent of the axis lengths and of the number of possible choices of argument.

### One affine chart for all directions

[OrdersMetricLiftDifference](proofs/cyclic-orders/OrdersMetricLiftDifference.lean) combines a single affine readout with the actual signed axis coefficients. The error costs only one term per axis, uniformly in its length.

### Reading back the hidden coordinates

[OrdersMetricLiftResult](proofs/cyclic-orders/OrdersMetricLiftResult.lean) proves the simultaneous metric difference formula for one matched affine chart. It recovers the original value and each integer congruence from the same equality. It assumes the scaled affine lifting theorem at the stated input size.

### Fixing the column on the original agreement set

[OrdersMetricRestorePair](proofs/cyclic-orders/OrdersMetricRestorePair.lean) selects one actual column and retains both tags on popular fibres. [OrdersMetricRestoreColumn](proofs/cyclic-orders/OrdersMetricRestoreColumn.lean) approximates that column by a single affine function using its original additive-quadruple estimate.

### Restoring the frozen column

[OrdersMetricPairForms](proofs/cyclic-orders/OrdersMetricPairForms.lean) restores an absolute value from a same-tag difference and a fitted column. [OrdersMetricPairSubstitute](proofs/cyclic-orders/OrdersMetricPairSubstitute.lean) absorbs the fixed translate into one vector-valued separately affine formula.

### Evaluation on points of sparse agreement

[OrdersMetricPairPoint](proofs/cyclic-orders/OrdersMetricPairPoint.lean) combines the two live lifts of the row with the column lift, keeping exactly the same number of hidden coordinates. Every coordinate congruence and the main metric bound hold for the same hidden vector.

### Return to the original triples

[OrdersMetricPairOn](proofs/cyclic-orders/OrdersMetricPairOn.lean) pulls the common separately affine formula back to triples of the given set, preserving the visible dimensions, the hidden list and the error map.

### Quantitative recovery on a matched source

[OrdersMetricReturnRecover](proofs/cyclic-orders/OrdersMetricReturnRecover.lean) selects a fixed column on the original agreement set and obtains a common formula at the triple level. [OrdersMetricReturnRadius](proofs/cyclic-orders/OrdersMetricReturnRadius.lean) bounds the metric radius and the hidden lifts by a single exponential in the bit scale.

### From a surface to a triple-level formula

[OrdersMetricReadSurface](proofs/cyclic-orders/OrdersMetricReadSurface.lean) uses a single prime threshold and linear bit cost for the simultaneous slope chart and the column fit. The error is measured in the original metric and the hidden rank stays equal to the column count.

### The scaled pair theorem on the original triples

[OrdersMetricPairComplete](proofs/cyclic-orders/OrdersMetricPairComplete.lean) proves `Cyclic.Orders.Joint.MetricWord.pair`. Fix b and A first. For sufficiently large t with t ≤ v ≤ t^b and then large prime p, the two line estimates for the chosen companion and density at least 2^(−v) give a restriction of density at least 2^(−Cv) with a common multiplier, two visible lift lists of dimension at most Cv, and at most Cvt hidden coordinates. The lifted error and these coordinates are bounded by 2^(Cv), irrespective of the periods.

### All companion directions on one restriction

[OrdersMetricPairSimultaneous](proofs/cyclic-orders/OrdersMetricPairSimultaneous.lean) keeps all three formulae on a single positive-density subset of the actual triples. [OrdersMetricPairScaled](proofs/cyclic-orders/OrdersMetricPairScaled.lean) preserves the individual length divisors of the source error tuple.

### Coordinate estimates on the scaled tuple

[OrdersMetricPairBundle](proofs/cyclic-orders/OrdersMetricPairBundle.lean) gives the three simultaneous formulas for a product of scaled directions. In each component the error is divided by its own axis length. All components use exactly the same hidden vector and the same two visible lifts for that direction.

### Simultaneous companion reads in the integer packet

[OrdersMetricReturnInteger](proofs/cyclic-orders/OrdersMetricReturnInteger.lean) keeps the original integer dictionary and all earlier equations on the same restricted triples. The three new formulas have uniform visible and hidden bounds.

### Adding the formulas to the coarsely measured packet

[OrdersMetricReturnUse](proofs/cyclic-orders/OrdersMetricReturnUse.lean) turns `WithWord` into `WithPairs` at the product dimension used by the packet. [OrdersMetricReturnThreshold](proofs/cyclic-orders/OrdersMetricReturnThreshold.lean) chooses the threshold before the group and the slopes.

### Three simultaneous affine pair formulas on a fifth-norm packet

[OrdersMetricFifthPairs](proofs/cyclic-orders/OrdersMetricFifthPairs.lean) supplies the integer packet with all three companion formulas on one actual restriction, with linear visible bit bounds and at most a constant times t^(b+1) hidden coordinates per direction.

### Evaluation on the full fine integers

[OrdersMetricReturnClear](proofs/cyclic-orders/OrdersMetricReturnClear.lean) chooses the lower lift once per companion pair, before evaluating at the remaining argument. It contracts the scaled error at the actual fine integer vector. One bounded product clears all three denominators.

### Undoing the short-period projection

[OrdersMetricReturnUndo](proofs/cyclic-orders/OrdersMetricReturnUndo.lean) restores one bounded real vector on the full difference after the three scaled slope corrections. It gives the exact real equality and all integer residue constraints simultaneously.

### Real readout on the original triple

[OrdersMetricReturnOne](proofs/cyclic-orders/OrdersMetricReturnOne.lean) recovers one lifted error and three lower tuples on each triple. The signed real equality and every integer congruence are simultaneous.

### Simultaneous lift from the scaled packet

[OrdersMetricReturnDecode](proofs/cyclic-orders/OrdersMetricReturnDecode.lean) uses the same three denominators on the full restricted triple set. All component estimates are lifted at the end, with the coarse integer word still separate.

### From companion charts to an exact real readout

[OrdersMetricReturnFull](proofs/cyclic-orders/OrdersMetricReturnFull.lean) lifts the full difference only after all three slopes have been evaluated at the true integer arguments. The old coarse word remains a separate term.

### The resulting fifth-norm arithmetic statement

[OrdersMetricFifthReadout](proofs/cyclic-orders/OrdersMetricFifthReadout.lean) binds the exact real and residue identities to a fifth-norm packet. It takes real inputs on a sufficiently large prime cycle, with the comparison and precision bounds displayed in the statement.

### Size of the lifted error

[OrdersMetricFifthBounds](proofs/cyclic-orders/OrdersMetricFifthBounds.lean) bounds the top error including the final period reinstatement, independently of the individual axis lengths.

## Pair layers and dual probes

### Opposite pair layers

[OrdersReturnLayerNew](proofs/cyclic-orders/OrdersReturnLayerNew.lean) places both the original plane measurements and the scaled slope measurements in the same form. The hidden vector is a function of just the opposite pair.

### Original measurements on actual triples

[OrdersReturnLayerTable](proofs/cyclic-orders/OrdersReturnLayerTable.lean) verifies all three projections, their original width and the identity with the hidden tuple in the packet.

### Real inputs to the final mixed terms

[OrdersReturnLayerAxes](proofs/cyclic-orders/OrdersReturnLayerAxes.lean) reads the fine coefficients as linear forms of the visible chart. [OrdersReturnLayerCoarse](proofs/cyclic-orders/OrdersReturnLayerCoarse.lean) does the same with the coarse digits and one constant position. The exact identities hold at the original integer inputs.

### A two-level real presentation

[OrdersReturnLayerSheet](proofs/cyclic-orders/OrdersReturnLayerSheet.lean) separates the ordinary triaffine expression and the two sets of bilinear inputs. A single top vector carries both the real output and the simultaneous integer congruences. The dictionary has its own rank and alphabet bounds.

### Assembly from the actual inputs

[OrdersReturnLayerBuild](proofs/cyclic-orders/OrdersReturnLayerBuild.lean) identifies the two layer contributions and the coarse integer table on the original triple. [OrdersReturnLayerIdentity](proofs/cyclic-orders/OrdersReturnLayerIdentity.lean) converts both equations with one common top vector and fixes the sign of each component.

### Uniform control of the two layers

[OrdersReturnLayerBounded](proofs/cyclic-orders/OrdersReturnLayerBounded.lean) prices the three multipliers, the coarse labels and all visible or hidden lists. [OrdersReturnLayerExpose](proofs/cyclic-orders/OrdersReturnLayerExpose.lean) outputs one presentation on a popular subset of the original graph.

### Eliminate the auxiliary data

[OrdersReturnLayerTransfer](proofs/cyclic-orders/OrdersReturnLayerTransfer.lean) extracts just a sheet and its retained domain from the packet.

### Uniform height budget

[OrdersReturnLayerCharge](proofs/cyclic-orders/OrdersReturnLayerCharge.lean) makes the top radius polynomial in the reciprocal density with a constant independent of the scale and the prime.

### Fix all thresholds before the scale

[OrdersReturnLayerFixed](proofs/cyclic-orders/OrdersReturnLayerFixed.lean) makes the choices in the required order. The scale threshold, prime threshold and function remain explicitly quantified.

### The two-level response on a genuine triple graph

[OrdersReturnLayerFifth](proofs/cyclic-orders/OrdersReturnLayerFifth.lean) proves `Joint.Response.fifth_sheet` on a popular part of the actual graph of a real input. For each fixed b ≥ 3 the ordinary bit budget is O(t^b), the pair widths are O(t^(b+1)), the top width is O(t^(2b+2)), and the separate dictionary has O(t^(3b)) positions and O(t^(2b)) bits of entropy. The same top lift satisfies the real identity and the residue equation. Reclosure and analytic inversion remain separate steps.

### Exact bounded correction by a graph lattice

[OrdersRecloseGraph](proofs/cyclic-orders/OrdersRecloseGraph.lean) scales the graph of a real linear map until each short integer direction lies in its exact kernel. [OrdersRecloseTube](proofs/cyclic-orders/OrdersRecloseTube.lean) shows that a long basis vector has an integral pullback dual in the test tube. [OrdersRecloseRound](proofs/cyclic-orders/OrdersRecloseRound.lean) and [OrdersRecloseTransfer](proofs/cyclic-orders/OrdersRecloseTransfer.lean) then round the short coordinates. This gives an exact kernel correction for every finite-dimensional target, with no bound on the coefficients of the real map.

### Keep the actual readout while replacing lower coordinates

[OrdersRecloseRetract](proofs/cyclic-orders/OrdersRecloseRetract.lean) constructs an integral retraction onto the integral points of the selected real subspace. [OrdersRecloseCorrection](proofs/cyclic-orders/OrdersRecloseCorrection.lean) separates its integral part and establishes the bounded replacement lemma for every real readout under the dual integrality condition.

### Simultaneous ordinary Freiman cuts

[OrdersRecloseCut](proofs/cyclic-orders/OrdersRecloseCut.lean) applies one finite coloring on a popular triple domain for all ordinary lists. [OrdersRecloseOrdinary](proofs/cyclic-orders/OrdersRecloseOrdinary.lean) specializes to the shared lift and all twelve visible lists in a sheet.

### Pair residues on the actual projected domain

[OrdersRecloseRestriction](proofs/cyclic-orders/OrdersRecloseRestriction.lean) passes the visible cuts to both types of opposite pairs. [OrdersRecloseResidue](proofs/cyclic-orders/OrdersRecloseResidue.lean) proves that the lower residues before reduction are separately Freiman on the resulting pair projections.

### Actual joint completion for pair projections

[OrdersRecloseSlice](proofs/cyclic-orders/OrdersRecloseSlice.lean) obtains a fixed completion of all surviving pairs in one direction by a second-moment estimate. [OrdersRecloseShadows](proofs/cyclic-orders/OrdersRecloseShadows.lean) iterates it for the three directions. The resulting restriction costs at most eight times the input exponent plus seven and works for all valid pair functions at once.

### Ordinary preparation on genuine fifth-norm data

[OrdersReclosePrepared](proofs/cyclic-orders/OrdersReclosePrepared.lean) achieves the simultaneous visible cuts at polynomial cost while preserving the two real representations and all exponents.

### The integral square errors

[OrdersRecloseDiscrepancy](proofs/cyclic-orders/OrdersRecloseDiscrepancy.lean) bounds the two possible discrepancies of each lift on the projected domain and gives their exact integer coordinates.

### Reselection for a graph-independent target

[OrdersRecloseParseval](proofs/cyclic-orders/OrdersRecloseParseval.lean) proves the reverse fifth-norm implication from any real heavy triple graph. [OrdersReclosePower](proofs/cyclic-orders/OrdersReclosePower.lean) accommodates the fixed scale cutoff. Reselection does not assert an approximation on the prescribed graph.

### Reduction to analytic tests on prepared data

[OrdersRecloseReselect](proofs/cyclic-orders/OrdersRecloseReselect.lean) shows that a test on prepared data at any one fixed exponent b ≥ 3 suffices for the joint fifth-order conclusion. The analytic hypothesis is explicit. The output does not claim a prescribed graph or chain certificate.

### Round inside the congruence

[OrdersRecloseMatrix](proofs/cyclic-orders/OrdersRecloseMatrix.lean) separates the integral matrix and its bounded remainder. [OrdersRecloseShear](proofs/cyclic-orders/OrdersRecloseShear.lean) appends the mixed input while absorbing the remainder. [OrdersRecloseTests](proofs/cyclic-orders/OrdersRecloseTests.lean) proves the exact real identity and the integral test for any further replacement of the mixed input.

### Uniform angular tests on actual line squares

[OrdersRecloseFour](proofs/cyclic-orders/OrdersRecloseFour.lean) eliminates the ordinary four-point terms and the unobserved integral discrepancy of the top lift. [OrdersRecloseAngle](proofs/cyclic-orders/OrdersRecloseAngle.lean) keeps the entire contribution of the dictionary as a phase using the same functional on every square.

### From short annihilators to a real subspace

[OrdersRecloseSaturation](proofs/cyclic-orders/OrdersRecloseSaturation.lean) uses a single nonzero minor of a bounded integer family to control its entire real span at sufficiently large primes. [OrdersRecloseKernel](proofs/cyclic-orders/OrdersRecloseKernel.lean) applies this to the family of weak rows of the retained probes.

### Conditional selection of dual probes

[OrdersRecloseDrop](proofs/cyclic-orders/OrdersRecloseDrop.lean) measures the effect of an exact kernel restriction on the dimension of the remaining frequency vectors. [OrdersRecloseSelection](proofs/cyclic-orders/OrdersRecloseSelection.lean) simultaneously certifies all cuts with an explicit budget for the total number of detectors.

### Detection of the small images

[OrdersRecloseArc](proofs/cyclic-orders/OrdersRecloseArc.lean) bounds the probability of a short interval under multiplication by a random scalar. [OrdersRecloseDetect](proofs/cyclic-orders/OrdersRecloseDetect.lean) selects a list of b multipliers detecting all nonzero elements in an image of size at most 2^(nb).

### A single list of scalar tests

[OrdersRecloseJoint](proofs/cyclic-orders/OrdersRecloseJoint.lean) imposes all the conditional restrictions with at most b times the ambient dimension many tests. The initial set of probes can be infinite.

### Extend the readout by actual detector columns

[OrdersRecloseColumns](proofs/cyclic-orders/OrdersRecloseColumns.lean) adds columns with zero coordinate in the original representation. [OrdersRecloseGuard](proofs/cyclic-orders/OrdersRecloseGuard.lean) shows that each dual test on this extension detects every chosen phase. The operator bound uses only a constant change of precision.

### Realize the conditional restrictions

[OrdersRecloseCover](proofs/cyclic-orders/OrdersRecloseCover.lean) packages the small-image selection and extension of the real list. Its realization hypothesis is a pointwise criterion on integral probes.

### Realize tests by centered residues

[OrdersRecloseRealize](proofs/cyclic-orders/OrdersRecloseRealize.lean) and [OrdersRecloseExtension](proofs/cyclic-orders/OrdersRecloseExtension.lean) realize every indexed scalar test on a linear list of residue frequencies. The extension theorem has no realization assumption.

### Simultaneous large images and annihilation

[OrdersRecloseTrio](proofs/cyclic-orders/OrdersRecloseTrio.lean) and [OrdersRecloseSimultaneous](proofs/cyclic-orders/OrdersRecloseSimultaneous.lean) handle three variable-width lists with one extension. Every bounded discrepancy outside the weak space produces more than the cutoff number of frequencies. Every integral vector inside is annihilated on the enlarged tube.

### Exceptional sets by Parseval

[OrdersRecloseBias](proofs/cyclic-orders/OrdersRecloseBias.lean) and [OrdersRecloseOffsets](proofs/cyclic-orders/OrdersRecloseOffsets.lean) show that a set contained in a short phase interval for every frequency in S has density at most 4/|S|. The location of each interval is arbitrary.

### Common exception for fixed labels

[OrdersRecloseFiber](proofs/cyclic-orders/OrdersRecloseFiber.lean) bounds the exceptional mass of the two fixed labels after taking a union over the actual discrepancy and dictionary choices. Its offsets can depend on both the probe and the second fixed label.

### Keep the coarse difference in the count

[OrdersRecloseLabels](proofs/cyclic-orders/OrdersRecloseLabels.lean) bounds the joint alphabet of two integer discrepancies and a four-term dictionary difference. [OrdersRecloseExceptions](proofs/cyclic-orders/OrdersRecloseExceptions.lean) proves the exceptional measure bound and recovers membership in the selected space outside it.

### Recover both directions at once

[OrdersRecloseBoth](proofs/cyclic-orders/OrdersRecloseBoth.lean) controls both discrepancies for every allowed pair of fixed labels. [OrdersRecloseTrim](proofs/cyclic-orders/OrdersRecloseTrim.lean) removes the exceptional pairs in all three directions at a loss of one bit.

### Remove the exceptional pairs

[OrdersRecloseWide](proofs/cyclic-orders/OrdersRecloseWide.lean) fixes the discrepancy boxes before selecting the frequencies. [OrdersRecloseGood](proofs/cyclic-orders/OrdersRecloseGood.lean) relates the threshold to the two row widths, the dictionary alphabet and the requested density. The surviving set uses one collection of probes.

## Mixed products and period frames

### Linear readout of the mixed products

[OrdersTensorStack](proofs/cyclic-orders/OrdersTensorStack.lean) places the exact mixed terms of a sheet in one coordinate list. [OrdersTensorRead](proofs/cyclic-orders/OrdersTensorRead.lean) verifies its linear evaluations against the old term and the joint real and residue output.

### Rank and size of the mixed list

[OrdersTensorCost](proofs/cyclic-orders/OrdersTensorCost.lean) charges the actual coordinate count and identifies all old single-slot factors as integers. [OrdersTensorBound](proofs/cyclic-orders/OrdersTensorBound.lean) proves the height bound without estimating any fine-axis length.

### Pass the real sheet through the integral shear

[OrdersTensorShear](proofs/cyclic-orders/OrdersTensorShear.lean) verifies both signs against the original equations. [OrdersTensorRealized](proofs/cyclic-orders/OrdersTensorRealized.lean) applies the generic shear on all retained triples and keeps the coarse contribution separate.

### Exact cancellation of the ordinary term

[OrdersTensorProduct](proofs/cyclic-orders/OrdersTensorProduct.lean) and [OrdersTensorBiAffine](proofs/cyclic-orders/OrdersTensorBiAffine.lean) handle the three argument orders of the separate affine terms. [OrdersTensorPure](proofs/cyclic-orders/OrdersTensorPure.lean) gives simultaneous cancellation on every supported line square.

### Apply the angular inequality to a prepared response

[OrdersTensorAngle](proofs/cyclic-orders/OrdersTensorAngle.lean) verifies the common offset on all three directions of the genuine sheet and gives the precision needed to reach the small angular threshold.

### Actual frequencies of the mixed discrepancy

[OrdersTensorIndexed](proofs/cyclic-orders/OrdersTensorIndexed.lean) discards integral old blocks from any integral dual test. [OrdersTensorAction](proofs/cyclic-orders/OrdersTensorAction.lean) computes each new slot on a genuine integer discrepancy as a cyclic character of the fixed input.

### Fixed frequency generators

[OrdersTensorWeights](proofs/cyclic-orders/OrdersTensorWeights.lean) identifies the dual frequency row with a linear combination of the original basis rows. The same generators therefore work for every integral dual test.

### Replace the actual opposite inputs

[OrdersTensorReplacement](proofs/cyclic-orders/OrdersTensorReplacement.lean) and [OrdersTensorChanged](proofs/cyclic-orders/OrdersTensorChanged.lean) prove the integral old change and factor every new change through an integral vector in its chosen weak space.

### Test the replacement with the same upper representative

[OrdersTensorWeak](proofs/cyclic-orders/OrdersTensorWeak.lean) converts annihilation into invisibility modulo one, and [OrdersTensorPass](proofs/cyclic-orders/OrdersTensorPass.lean) tests the repaired model against the realized list.

### Apply the exact graph-lattice correction

[OrdersTensorSelect](proofs/cyclic-orders/OrdersTensorSelect.lean) produces columns and weak spaces for the actual sheet. [OrdersTensorCorrect](proofs/cyclic-orders/OrdersTensorCorrect.lean) changes the upper residue formula without changing the real output or the coarse table. The bound on its new lift is explicit. Separate Freiman control of the surviving projections is a further step.

### The actual mixed square discrepancies

[OrdersTensorDiscrepancy](proofs/cyclic-orders/OrdersTensorDiscrepancy.lean) tracks the argument order on all six possible transverse lines. [OrdersTensorSlots](proofs/cyclic-orders/OrdersTensorSlots.lean) factors the alternating product. [OrdersTensorOriginals](proofs/cyclic-orders/OrdersTensorOriginals.lean) shows that every original block gives an integral discrepancy.

### Two characters on each fixed line

[OrdersTensorTransverse](proofs/cyclic-orders/OrdersTensorTransverse.lean) factors the new positions and eliminates the moving slot. [OrdersTensorTurns](proofs/cyclic-orders/OrdersTensorTurns.lean) identifies the tested phase with the two fixed characters, using one pair of discrepancy rows for all probes.

### Turn the angular test into two actual kernel memberships

[OrdersTensorScreen](proofs/cyclic-orders/OrdersTensorScreen.lean) chooses the functional on each probe before any line square. [OrdersTensorBoth](proofs/cyclic-orders/OrdersTensorBoth.lean) applies the two-character result on the actual sheet, keeping the dictionary difference, to force both transverse discrepancies into their selected spaces.

### One common good restriction

[OrdersTensorTrim](proofs/cyclic-orders/OrdersTensorTrim.lean) proves that all transverse discrepancies on every retained square belong to the selected spaces. The only loss in density at this step is one dyadic bit.

### Actual projected pair functions

[OrdersTensorSlices](proofs/cyclic-orders/OrdersTensorSlices.lean) obtains real separate Freiman identities on each fixed completion. [OrdersTensorProjected](proofs/cyclic-orders/OrdersTensorProjected.lean) retains a common completion on all three pair projections. The conclusion applies to every map killing the integral points of the chosen spaces, including the remainder after integral retraction.

### Quantitative reclosure of a prepared sheet

[OrdersTensorGather](proofs/cyclic-orders/OrdersTensorGather.lean) chooses the simultaneous weak spaces and the retained domain. [OrdersTensorPrice](proofs/cyclic-orders/OrdersTensorPrice.lean) gives explicit dimension and height estimates. [OrdersTensorReclose](proofs/cyclic-orders/OrdersTensorReclose.lean) changes the upper lift with the actual table and the original real output, preserving separate Freiman identities on all retained pair projections.

### Reclosure on the fifth-norm graph

[OrdersTensorRates](proofs/cyclic-orders/OrdersTensorRates.lean) preserves the exponent of the upper rank and bounds the corrected lift polynomially. [OrdersTensorFifth](proofs/cyclic-orders/OrdersTensorFifth.lean) supplies that representation on a popular subset of the original heavy graph. This is the structural reclosure result. Compression of the opposite pairs and the analytic test are further steps.

### The sheet on a prescribed scalar graph

[OrdersArbitraryPlanes](proofs/cyclic-orders/OrdersArbitraryPlanes.lean) starts directly at `first_return` with a specified domain and a real scalar function. [OrdersArbitrarySlopes](proofs/cyclic-orders/OrdersArbitrarySlopes.lean) uses its supplied separate Freiman identities. [OrdersArbitraryWord](proofs/cyclic-orders/OrdersArbitraryWord.lean) and [OrdersArbitrarySheet](proofs/cyclic-orders/OrdersArbitrarySheet.lean) retain the original function throughout. The result `Joint.Response.arbitrary_sheet` takes just the density and separate real Freiman hypotheses at the prime, with the same exponents as the fifth-norm construction.

### Vector readouts of the period frame

[OrdersFractionScalar](proofs/cyclic-orders/OrdersFractionScalar.lean) uses an irrational scalar readout to retain the integer kernel of an integral real matrix. [OrdersFractionRead](proofs/cyclic-orders/OrdersFractionRead.lean) then factors the original vector-valued readout through the entire real frame, using the spanning property of its integral kernel.

### From row and column alphabets to one common list

[OrdersFractionPopular](proofs/cyclic-orders/OrdersFractionPopular.lean) counts labels occurring in many columns. [OrdersFractionAlphabet](proofs/cyclic-orders/OrdersFractionAlphabet.lean) shows that on a set of density at least 2^(-n) with at most 2^m labels per row and column, one can retain density 2^(-n-1) using at most 2^(2m+n+1) labels in total.

### Count integer values on low-rank lines

[OrdersFractionMinor](proofs/cyclic-orders/OrdersFractionMinor.lean) selects a coordinate minor on an affine image. [OrdersFractionLine](proofs/cyclic-orders/OrdersFractionLine.lean) bounds the alphabet on a line by the dimension of this image and the side lengths.

### Retain pair restrictions on genuine triples

[OrdersFractionCompletion](proofs/cyclic-orders/OrdersFractionCompletion.lean) cuts by completion density, and [OrdersFractionLift](proofs/cyclic-orders/OrdersFractionLift.lean) lifts a popular selection of the surviving pairs back to triples. The argument applies to any hereditary pair conclusion.

### Separate the real fractional and integer parts

[OrdersFractionArc](proofs/cyclic-orders/OrdersFractionArc.lean) obtains a constant shift into a radius-1/8 interval for each position. [OrdersFractionFreeze](proofs/cyclic-orders/OrdersFractionFreeze.lean) preserves both exact separate Freiman identities at a cost of two density bits per coordinate.

### Adjustable exponents for the fifth-order arithmetic

[OrdersTallScale](proofs/cyclic-orders/OrdersTallScale.lean) fits the arithmetic halving schedule to any label exponent at least eight. With label budget t^b, the auxiliary word scale uses t^(b+1) bits and the test entropy uses t^(2b+1) bits.

### Arithmetic halving at the required scales

[OrdersTallRetention](proofs/cyclic-orders/OrdersTallRetention.lean) applies the checked retention theorem at the original label budget. [OrdersTallCounts](proofs/cyclic-orders/OrdersTallCounts.lean) controls the bounded parameter range. [OrdersTallHalve](proofs/cyclic-orders/OrdersTallHalve.lean) returns the two separate costs for every chosen label exponent.

### Adjustable scales for the real coefficient tests

[OrdersTallSystems](proofs/cyclic-orders/OrdersTallSystems.lean) records the two budgets for line ranks and for the coefficient test box. [OrdersTallRechart](proofs/cyclic-orders/OrdersTallRechart.lean) reduces exact resolution at these scales to the two directional integrality tests.

### Cover coefficient tests on the larger word scale

[OrdersTallCover](proofs/cyclic-orders/OrdersTallCover.lean) restricts the affine observations and the visible position to a common cell for counting. The bound uses the original line rank and the larger word precision.

### Enlarge common slopes at the adjustable scale

[OrdersTallFrequencies](proofs/cyclic-orders/OrdersTallFrequencies.lean) packs the rounded classes into a bounded number of new characters. [OrdersTallSlope](proofs/cyclic-orders/OrdersTallSlope.lean) appends the same centered lifts on the entire set, with a uniform bound on the coefficients.

### One-axis comparison with separate budgets

[OrdersTallAxisSelect](proofs/cyclic-orders/OrdersTallAxisSelect.lean) chooses a common test family on many rows. [OrdersTallAxisCut](proofs/cyclic-orders/OrdersTallAxisCut.lean) corrects on the span of close differences. [OrdersTallAxisStep](proofs/cyclic-orders/OrdersTallAxisStep.lean) assembles the first direction, preserving equality of corrections on congruent rows.

### Apply the comparison in both directions

[OrdersTallTests](proofs/cyclic-orders/OrdersTallTests.lean) applies all the integer tests to each line at once. [OrdersTallReverse](proofs/cyclic-orders/OrdersTallReverse.lean) keeps rank control after subtracting the first correction. [OrdersTallIntegral](proofs/cyclic-orders/OrdersTallIntegral.lean) proves integrality in both directions in the final coordinates. [OrdersTallResolve](proofs/cyclic-orders/OrdersTallResolve.lean) obtains the simultaneous real readout for every label exponent at least eight.

### Normalize the period lattice at the larger radius

[OrdersTallFrame](proofs/cyclic-orders/OrdersTallFrame.lean) applies the lattice estimate at the chosen word exponent. [OrdersTallWidths](proofs/cyclic-orders/OrdersTallWidths.lean) bounds the number of exceptional periods and the number of directions complementary to the selected integer tests at the smaller label exponent.

### Normalize the projected pair in one frame

[OrdersFractionNormalize](proofs/cyclic-orders/OrdersFractionNormalize.lean) combines the scalar period argument and exact real factorization for an integral vector-valued readout. It returns the common vector frame, all genuine line identities and the moderate subsystem.

### A common unsplit integer tuple

[OrdersFractionRaw](proofs/cyclic-orders/OrdersFractionRaw.lean) uses the exact coefficient tests to select a common list of raw integer equations and a small complementary set of positions. [OrdersFractionDecode](proofs/cyclic-orders/OrdersFractionDecode.lean) proves the decoding equality for all real linear readouts of the original tuple.

### Count the actual selected words

[OrdersFractionAffine](proofs/cyclic-orders/OrdersFractionAffine.lean) and [OrdersFractionRank](proofs/cyclic-orders/OrdersFractionRank.lean) bound the affine rank of the selected integer words on each retained row and column. [OrdersFractionJoint](proofs/cyclic-orders/OrdersFractionJoint.lean) gives a common bound for the joint alphabet with one bit of density loss.

### Keep the Freiman equations on the retained set

[OrdersFractionSeparate](proofs/cyclic-orders/OrdersFractionSeparate.lean) proves the exact integer Freiman law from the original line identities. [OrdersFractionRetain](proofs/cyclic-orders/OrdersFractionRetain.lean) retains the same tuple with its common alphabet bound.

### Retain a margin for comparisons on cubes

[OrdersFractionMargin](proofs/cyclic-orders/OrdersFractionMargin.lean) uses fourteen bits per angle in total to retain a common interval of length one ten-thousandth. This leaves room for the sum over thirty-six translated mixed differences. [OrdersFractionPositions](proofs/cyclic-orders/OrdersFractionPositions.lean) collects exceptional and complementary entries into one nonrepeating list.

### Count the retained integer parts

[OrdersFractionBoxes](proofs/cyclic-orders/OrdersFractionBoxes.lean) counts the integer box from the product of individual widths. [OrdersFractionFloors](proofs/cyclic-orders/OrdersFractionFloors.lean) charges the entire list of retained floors to the original period frame.

### Select a common integer graph on the moderate coordinates

[OrdersFractionSelectionCost](proofs/cyclic-orders/OrdersFractionSelectionCost.lean) charges the alphabet from the two rank estimates. [OrdersFractionSelection](proofs/cyclic-orders/OrdersFractionSelection.lean) obtains an exact simultaneous readout with genuine separate Freiman laws and the alphabet bound on one common domain.

### Recombine every linear readout

[OrdersFractionCongruent](proofs/cyclic-orders/OrdersFractionCongruent.lean) pulls the fractional congruences back to the common visible lifts. [OrdersFractionJoin](proofs/cyclic-orders/OrdersFractionJoin.lean) gives the exact real equality for every readout using the same fractional coordinates, floors and selected integers.

### Package the exact vector representation on actual pair domains

[OrdersFractionCertificate](proofs/cyclic-orders/OrdersFractionCertificate.lean) records one common list of angles, two unsplit integer lists and their joint alphabet and width bounds. [OrdersFractionHereditary](proofs/cyclic-orders/OrdersFractionHereditary.lean) preserves that representation under further restrictions.

### Fractional reduction of a genuinely additive vector projection

[OrdersFractionAssemble](proofs/cyclic-orders/OrdersFractionAssemble.lean) puts the bounded angles, their integer parts and the selected equations on one common restriction. [OrdersFractionCompress](proofs/cyclic-orders/OrdersFractionCompress.lean) proves the vector projection theorem with explicit powers for every label exponent at least eight. The separate Freiman hypothesis concerns only the projection.

### Return from one projected pair to actual triples

[OrdersFractionOpposite](proofs/cyclic-orders/OrdersFractionOpposite.lean) uses the original bounded coordinates and the integral retraction from reclosure. [OrdersFractionRestore](proofs/cyclic-orders/OrdersFractionRestore.lean) produces a hereditary certificate on the true pair projection of a popular triple restriction.

### Compress all three genuine pair projections of the fifth-norm input

[OrdersFractionThree](proofs/cyclic-orders/OrdersFractionThree.lean) carries the three pair certificates to a common restriction of the triple graph. [OrdersFractionFifth](proofs/cyclic-orders/OrdersFractionFifth.lean) applies this to the actual input after reclosure, preserving its coarse table, corrected congruences and exact scalar readout. The analytic test remains a separate requirement.

### Substitute the expanded opposite pairs in the corrected top

[OrdersFractionRepair](proofs/cyclic-orders/OrdersFractionRepair.lean) absorbs the retracted ordinary residues in biaffine forms on the enlarged visible coordinates. [OrdersFractionExpansion](proofs/cyclic-orders/OrdersFractionExpansion.lean) assembles the vector equation using the common lists. [OrdersFractionSubstitute](proofs/cyclic-orders/OrdersFractionSubstitute.lean) substitutes those equations into the reclosed congruence with the original table.

## Diagonal averages and phase decomposition

### Keep the mask during diagonal averaging

[OrdersPolarMask](proofs/cyclic-orders/OrdersPolarMask.lean) identifies the exact indicator of the simultaneous translated cubes. [OrdersPolarDiagonal](proofs/cyclic-orders/OrdersPolarDiagonal.lean) proves the masked inequality with a sample space independent of both the test vector and the input function.

### Use the top congruence only on integral rows

[OrdersPolarInternal](proofs/cyclic-orders/OrdersPolarInternal.lean) records the internal character list and its exact integral rows on the displacement lattice. [OrdersPolarSubstitution](proofs/cyclic-orders/OrdersPolarSubstitution.lean) bounds the residual by the actual bounded top vector regardless of the height of the congruence representative.

### Retain the external character in the scalar formula

[OrdersPolarExternal](proofs/cyclic-orders/OrdersPolarExternal.lean) bounds the error of rounding the external table using its actual integer coefficients. [OrdersPolarOpened](proofs/cyclic-orders/OrdersPolarOpened.lean) tracks the measured frequency with that field character subtracted, using the clock and the internal top characters alone.

### Measure the actual frequency with its external character retained

[OrdersPolarUnits](proofs/cyclic-orders/OrdersPolarUnits.lean) clears the initial real normalization before rounding any coefficients. [OrdersPolarMeasured](proofs/cyclic-orders/OrdersPolarMeasured.lean) applies the integral opening to the expanded pair representation, keeping every coarse coefficient outside the measured list.

### Use the existing clock for the external character

[OrdersPolarClock](proofs/cyclic-orders/OrdersPolarClock.lean) returns the external character to the measured frequency at no new dimension or error. [OrdersPolarMarked](proofs/cyclic-orders/OrdersPolarMarked.lean) makes the derivative vanish outside the marked set. [OrdersPolarMean](proofs/cyclic-orders/OrdersPolarMean.lean) identifies its score with the masked fourth moment.

### Diagonal transfer of masked fourth mass

[OrdersPolarFreeze](proofs/cyclic-orders/OrdersPolarFreeze.lean) integrates the auxiliary translates before fixing the diagonal sample. [OrdersPolarTransfer](proofs/cyclic-orders/OrdersPolarTransfer.lean) applies a positive kernel to transfer the fourth-mass estimate on all the marked cubes, at linear bit cost for fixed order.

### Recover fourth mass at the original heavy atoms

[OrdersPolarAtom](proofs/cyclic-orders/OrdersPolarAtom.lean) connects the real derivative spectrum to the complex fourth-power weights. [OrdersPolarSource](proofs/cyclic-orders/OrdersPolarSource.lean) uses the actual selected frequencies on the original triple restriction and restores the external character on the clock.

### Recover a genuine derivative graph on the translated cubes

[OrdersPolarRecover](proofs/cyclic-orders/OrdersPolarRecover.lean) extracts one heavy atom for the original function on the active set. [OrdersPolarDiagonalTriple](proofs/cyclic-orders/OrdersPolarDiagonalTriple.lean) transfers the original triple graph with a signed external clock term and the exact translated mask.

### Apply the masked fourth-mass transfer to the reclosed graph

[OrdersPolarCost](proofs/cyclic-orders/OrdersPolarCost.lean) bounds the displacement dimension and error at the original bit scale. [OrdersPolarActual](proofs/cyclic-orders/OrdersPolarActual.lean) produces a genuine heavy derivative graph with all translated vertices on the selected set and the external character represented on its clock.

### Select the marked diagonal from the fifth-norm hypothesis

[OrdersPolarFifth](proofs/cyclic-orders/OrdersPolarFifth.lean) keeps the calibration of the original triple while extracting the genuine measured derivative graph after diagonal averaging. It retains every translated vertex and keeps the external term on the clock.

### Separate the signed external character after diagonal transfer

[OrdersPolarInteger](proofs/cyclic-orders/OrdersPolarInteger.lean) removes an arbitrary integer multiple of the clock from the measured linear phase. [OrdersPolarSigned](proofs/cyclic-orders/OrdersPolarSigned.lean) identifies the multiplier on the same vertices used by the mask. The original tolerance is unchanged.

### Keep the same external generators on all translated cubes

[OrdersPolarWord](proofs/cyclic-orders/OrdersPolarWord.lean) writes the external term with the original generators and the signed integer word on the marked vertices. [OrdersPolarWordBounds](proofs/cyclic-orders/OrdersPolarWordBounds.lean) bounds the increase in each coordinate by nine bits at order three.

### Control the signed contribution of the original external table

[OrdersPolarAlphabet](proofs/cyclic-orders/OrdersPolarAlphabet.lean) bounds the alphabet by a product of the old alphabets at the translated vertices. [OrdersPolarTable](proofs/cyclic-orders/OrdersPolarTable.lean) applies this count and the side bounds to the exact table and separates its field character with unchanged tolerance.

### Measured graph of the original derivative

[OrdersPolarGraph](proofs/cyclic-orders/OrdersPolarGraph.lean) records the common masked domain, heavy atoms and internal comparison after removing the signed external contribution. [OrdersPolarGenuine](proofs/cyclic-orders/OrdersPolarGenuine.lean) derives it directly from the real fifth-norm hypothesis. The remaining analytic comparisons and the construction of the joint witness are separate steps.

### Read the visible coordinates on all translated vertices

[OrdersPolarEdges](proofs/cyclic-orders/OrdersPolarEdges.lean) uses the additive equations on the coordinate support to identify all appearances of each increment. [OrdersPolarSupports](proofs/cyclic-orders/OrdersPolarSupports.lean) supplies the support hypotheses for the original and enlarged lists of the measured graph.

### Make the mixed difference independent of its base vertex

[OrdersPolarSquare](proofs/cyclic-orders/OrdersPolarSquare.lean) isolates the two ordered cross terms of a biaffine form on a cube. [OrdersPolarSmall](proofs/cyclic-orders/OrdersPolarSmall.lean) uses the strict margin to turn congruence into equality over the reals.

### Identify actual mixed differences across translated copies

[OrdersPolarPair](proofs/cyclic-orders/OrdersPolarPair.lean) uses the genuine mask and the lifted additive equations to obtain a common formula at all vertices. [OrdersPolarInvariant](proofs/cyclic-orders/OrdersPolarInvariant.lean) identifies the real mixed differences across translations and across base vertices.

### Recover the symmetric opposite-pair angles

[OrdersPolarSymmetric](proofs/cyclic-orders/OrdersPolarSymmetric.lean) adds the mixed differences across the same thirty-six translates and bounds the result in the reals. [OrdersPolarCross](proofs/cyclic-orders/OrdersPolarCross.lean) identifies the exact congruence with the two symmetric cross terms in the rescaled visible positions.

### Preserve the characters on the full group

[OrdersPolarDefects](proofs/cyclic-orders/OrdersPolarDefects.lean) bounds the simultaneous defects of a translated increment by two copies of the old set. [OrdersPolarRescale](proofs/cyclic-orders/OrdersPolarRescale.lean) undoes the diagonal slope and recovers the original characters with bounded heights.

### Retain the coarse table as an exact integer function of the new blocks

[OrdersPolarCoarse](proofs/cyclic-orders/OrdersPolarCoarse.lean) reads the coarse differences from the rescaled visible positions. [OrdersPolarDependence](proofs/cyclic-orders/OrdersPolarDependence.lean) proves equality of the original external words at each translated vertex and hence equality of their signed sums whenever the three coarse blocks agree.

### Separate the terms in one moving coefficient

[OrdersPolarFaces](proofs/cyclic-orders/OrdersPolarFaces.lean) matches the diagonal sign to the real third difference. [OrdersPolarMoving](proofs/cyclic-orders/OrdersPolarMoving.lean) expands the moving affine product with the full third discrepancy retained for integer words.

### Evaluate the product with each centered angle

[OrdersPolarClean](proofs/cyclic-orders/OrdersPolarClean.lean) shows exact vanishing of the third discrepancy of a centered pair. [OrdersPolarAngleProduct](proofs/cyclic-orders/OrdersPolarAngleProduct.lean) computes its product with any functional of the remaining ordinary slot on the actual translated cubes.

### Evaluate a moving product with an unsplit integer

[OrdersPolarDiscrepancy](proofs/cyclic-orders/OrdersPolarDiscrepancy.lean) defines the integer difference on each translated cube. [OrdersPolarIntegerProduct](proofs/cyclic-orders/OrdersPolarIntegerProduct.lean) proves the exact expansion keeping both the fixed terms and the moving contributions of the third discrepancies.

### Bound the integer discrepancies without splitting

[OrdersPolarWordSides](proofs/cyclic-orders/OrdersPolarWordSides.lean) controls each third discrepancy by eight times the actual side. [OrdersPolarTotalSides](proofs/cyclic-orders/OrdersPolarTotalSides.lean) combines the two parts of each mixed word over the translated copies and applies the bound to both retained lists.

### Evaluate the ordinary triaffine contribution

[OrdersPolarTriaffine](proofs/cyclic-orders/OrdersPolarTriaffine.lean) cancels the base points of all the affine forms. The thirty-six copies and the three rescalings give precisely one sixth of the permutation sum.

### Collect all rescaled ordinary lists

[OrdersPolarCollect](proofs/cyclic-orders/OrdersPolarCollect.lean) concatenates an arbitrary finite family of lifts. [OrdersPolarCommon](proofs/cyclic-orders/OrdersPolarCommon.lean) places the twenty-one visible lists of the measured graph in one common tuple retaining their linear readouts.

### Represent the ordinary contribution on the common visible tuple

[OrdersPolarAverage](proofs/cyclic-orders/OrdersPolarAverage.lean) rewrites the permutation sum as evaluation of one trilinear form. [OrdersPolarOrdinary](proofs/cyclic-orders/OrdersPolarOrdinary.lean) applies this representation to the product of a visible singleton and an ordinary biaffine term on the genuine masked cubes.

### Close the ordinary terms under linear combinations

[OrdersPolarPlain](proofs/cyclic-orders/OrdersPolarPlain.lean) collects the observations that give symmetric trilinear forms on the marked graph. [OrdersPolarOrdinaryBase](proofs/cyclic-orders/OrdersPolarOrdinaryBase.lean) verifies membership for a visible slot times an ordered opposite form.

### Read the ordinary terms of the actual sheet

[OrdersPolarPure](proofs/cyclic-orders/OrdersPolarPure.lean) evaluates every linear functional of the ordinary slope part. [OrdersPolarLower](proofs/cyclic-orders/OrdersPolarLower.lean) covers the coarse coefficients with the old residues and the ordinary biaffine terms of the expanded new pairs.

### Isolate the nonordinary terms of the actual mixed array

[OrdersPolarComponents](proofs/cyclic-orders/OrdersPolarComponents.lean) describes the linear closure of the ordinary terms and the three kinds of mixed product. [OrdersPolarArray](proofs/cyclic-orders/OrdersPolarArray.lean) proves that this closure contains all coordinates and thus every linear readout of the expanded array.

### Decompose the first-slot family without changing its displacement space

[OrdersPolarSplit](proofs/cyclic-orders/OrdersPolarSplit.lean) reads the exact affine opening in the original ordinary and expanded mixed terms. [OrdersPolarSweep](proofs/cyclic-orders/OrdersPolarSweep.lean) puts the full linear family into the same submodule and identifies its alternating sum with the signed phase.

### Select the coefficient rows linearly in the full displacement

[OrdersPolarChannels](proofs/cyclic-orders/OrdersPolarChannels.lean) constructs the observation space using the actual tagged products and the symmetric trilinear forms. [OrdersPolarLinearChoice](proofs/cyclic-orders/OrdersPolarLinearChoice.lean) factors the entire measured phase through this space, preserving its original displacement dimension.

## General arity and the joint bound through order four

### Select and reselect the true graph at arbitrary order

[OrdersAritySelected](proofs/cyclic-orders/OrdersAritySelected.lean) packages the simultaneous line equations and selected derivative masses for any positive number of labels. [OrdersArityReselect](proofs/cyclic-orders/OrdersArityReselect.lean) recovers the norm lower bound at the same bit scale. This permits a new choice of graph when the desired conclusion concerns only the input signal.

### Use a single real readout criterion at arbitrary arity

[OrdersArityReadout](proofs/cyclic-orders/OrdersArityReadout.lean) defines the test with sharp dimension and linear logarithmic cost. [OrdersArityTransfer](proofs/cyclic-orders/OrdersArityTransfer.lean) converts either selected graphs or any fixed power scale into the real-signal criterion. At order five the criterion is equivalent to `TripleTest`. The test itself remains an input.

### Deduce the simultaneous target from the general readout criterion

[OrdersArityStep](proofs/cyclic-orders/OrdersArityStep.lean) passes from the real exterior test and the preceding prime theorem to the next prime theorem for complex functions. [OrdersArityInduction](proofs/cyclic-orders/OrdersArityInduction.lean) allows a proof at any arity to use the strict lower results and its own power scale. The implication requires the readout step at every higher arity.

### Read full Fourier overlap at arbitrary arity

[OrdersArityOverlap](proofs/cyclic-orders/OrdersArityOverlap.lean) computes the nonnegative gain summed over all frequencies for a shared report. [OrdersArityIntegrated](proofs/cyclic-orders/OrdersArityIntegrated.lean) integrates before choosing the endpoint and charges only the mean approximation error. There is no loss depending on the number of reports or a prescribed atom.

### Reduce the all-order step to one integrated observation

[OrdersArityReport](proofs/cyclic-orders/OrdersArityReport.lean) gives the readout when the mean error of the observed pair is at most half the guaranteed overlap. [OrdersArityCriterion](proofs/cyclic-orders/OrdersArityCriterion.lean) allows different powers at each arity, with the lower-order conclusions available in the induction. Producing the overlap and the sharp observed approximation remains a hypothesis.

### Transport the order-three model and distance

[OrdersThreeMetric](proofs/cyclic-orders/OrdersThreeMetric.lean) maps chains back to the original coordinate model at equal cost. [OrdersThreeModel](proofs/cyclic-orders/OrdersThreeModel.lean) preserves the simultaneous Heisenberg decoder and lattice return and computes the commutator in the current coordinates.

### Verify both height bounds of the Heisenberg product

[OrdersThreeCommutator](proofs/cyclic-orders/OrdersThreeCommutator.lean) computes the coordinate commutator on arbitrary axes. [OrdersThreeHeights](proofs/cyclic-orders/OrdersThreeHeights.lean) identifies its mixed derivative with the same signed unit coefficient and realizes the model at unit height.

### One normalized witness at order three

[OrdersThreeQuotient](proofs/cyclic-orders/OrdersThreeQuotient.lean) retains the original orbit values in the conjugated pairing with both Lipschitz estimates. [OrdersThreeCombined](proofs/cyclic-orders/OrdersThreeCombined.lean) combines the Heisenberg theorem with a clock for least period and proves the third-order joint target for every positive modulus.

### State the full joint witness with a finite induction range

[OrdersArityThrough](proofs/cyclic-orders/OrdersArityThrough.lean) uses the three unconditional base orders and requires higher tests only through the requested norm order. [OrdersArityWitness](proofs/cyclic-orders/OrdersArityWitness.lean) makes both unit heights and both metric bounds explicit on the same orbit of least period. Orders two through four are unconditional. The higher-order statement requires the displayed test hypothesis.

### Use a marked subset of the reports

[OrdersArityMarked](proofs/cyclic-orders/OrdersArityMarked.lean) measures a report law by the mean Fourier mass at the original selected frequencies. [OrdersArityHits](proofs/cyclic-orders/OrdersArityHits.lean) lower bounds the total overlap using only successful marks. Each label tuple may have its own distribution.

### Permit unknown phases in the marked character estimate

[OrdersArityTolerance](proofs/cyclic-orders/OrdersArityTolerance.lean) converts mean approximation up to a scalar into a lower bound for Fourier mass. [OrdersArityAccuracyReport](proofs/cyclic-orders/OrdersArityAccuracyReport.lean) allows the scalar to depend on the actual tuple and its report. The integrated observed approximation remains explicit.

### Recover a common power from sparse agreement

[OrdersArityDisk](proofs/cyclic-orders/OrdersArityDisk.lean) controls the square of a geometric sum using only positive powers of a disk-valued input. [OrdersAritySparsePower](proofs/cyclic-orders/OrdersAritySparsePower.lean) extracts one power with a positive real mean on the entire space from a sparse set where the input is close to one.

### Return to the selected frequency after the common power

[OrdersArityPowerAtom](proofs/cyclic-orders/OrdersArityPowerAtom.lean) uses a field permutation to restore the original frequency. [OrdersAritySparseAtom](proofs/cyclic-orders/OrdersAritySparseAtom.lean) starts with a sparse set of accurate observations and obtains positive mean coefficient over the original tuple mask. The success set is absent from the output.

### Turn sparse comparison into an unmasked spectral estimate

[OrdersAritySigned](proofs/cyclic-orders/OrdersAritySigned.lean) uses the marked derivative atom and Cauchy–Schwarz to bound the full Fourier overlap from a signed comparison. [OrdersAritySparseGain](proofs/cyclic-orders/OrdersAritySparseGain.lean) obtains that overlap from a sparse clock comparison, with one power across all tuples and explicit bit losses.

### Remove factors that omit a label

[OrdersArityForward](proofs/cyclic-orders/OrdersArityForward.lean) identifies the clock derivative with the original forward cube for all parities. [OrdersArityRemove](proofs/cyclic-orders/OrdersArityRemove.lean) removes every factor missing a label by a box inequality, leaving the private term on a single rectangle.

### Select a common endpoint and rectangle

[OrdersArityFreeze](proofs/cyclic-orders/OrdersArityFreeze.lean) selects the endpoint from the full Fourier average, then a common rectangle after Jensen's inequality. [OrdersAritySignedClean](proofs/cyclic-orders/OrdersAritySignedClean.lean) starts from the selected graph, allowing an arbitrary private multiplier and a bounded factor omitting each direction. No support mask remains on the output.

### Handle sparse agreement up to all proper factors

[OrdersArityPowerFaces](proofs/cyclic-orders/OrdersArityPowerFaces.lean) shows that the common rescaled power preserves the missing directions and contracts out the tuple-only scalar. [OrdersAritySparseClean](proofs/cyclic-orders/OrdersAritySparseClean.lean) obtains a full-domain signed estimate for one rectangle, with all proper factors removed.

### Keep one choice of list entry independent of the clock

[OrdersArityCornerList](proofs/cyclic-orders/OrdersArityCornerList.lean) indexes the private choices on a rectangle with at most one original index per corner. [OrdersArityPrivateTest](proofs/cyclic-orders/OrdersArityPrivateTest.lean) gives a full-product signed estimate at the original signal. The index can depend on every step except the clock. Making this choice observable is a separate task.

### Select the original graph before the sparse comparison

[OrdersArityInputBounds](proofs/cyclic-orders/OrdersArityInputBounds.lean) bounds the gain exponent linearly in the input scale and the logarithm of the list size quadratically. [OrdersArityInitial](proofs/cyclic-orders/OrdersArityInitial.lean) chooses the graph using only the norm hypothesis. The remaining comparison must supply a short list and the required sparse approximation. The output still has a private index.

## Sampling and crossing estimates

### Retain the auxiliary Gram coefficient in the Weyl bound

[OrdersCrossingSubprobability](proofs/cyclic-orders/OrdersCrossingSubprobability.lean) permits weights with total mass at most one. [OrdersCrossingAverage](proofs/cyclic-orders/OrdersCrossingAverage.lean) expands the square before taking absolute values, retaining the auxiliary Gram coefficient alongside the phase kernel.

### Keep both factors in the fourth-power estimate

[OrdersCrossingBound](proofs/cyclic-orders/OrdersCrossingBound.lean) gives the joint bound with both the auxiliary coefficient and the Fourier kernel. [OrdersCrossingFourth](proofs/cyclic-orders/OrdersCrossingFourth.lean) orients the squared coefficients and applies the tensor factorization without any normalization loss for weights of total mass at most one.

### Obtain the joint eighth-power bound

[OrdersCrossingWeight](proofs/cyclic-orders/OrdersCrossingWeight.lean) controls the total joint weight without dividing by the spectral mass. [OrdersCrossingEighth](proofs/cyclic-orders/OrdersCrossingEighth.lean) keeps the absolute Gram coefficient when squaring the transformed kernel.

### Use every translation and frequency simultaneously

[OrdersCrossingPlane](proofs/cyclic-orders/OrdersCrossingPlane.lean) fixes the rows and alternating pairing on the entire phase space. [OrdersCrossingTensor](proofs/cyclic-orders/OrdersCrossingTensor.lean) proves a tensor factorization for all pairs of points, including different frequencies with the same translation.

### Evaluate the two factors at one difference

[OrdersCrossingAmbiguity](proofs/cyclic-orders/OrdersCrossingAmbiguity.lean) identifies the retained Gram norm with the true derivative mass. [OrdersCrossingPlaneBound](proofs/cyclic-orders/OrdersCrossingPlaneBound.lean) proves the eighth-power estimate on the whole plane with the alternating Fourier transform and the derivative evaluated at the same point.

### Specialize the difference weight to the true row spectra

[OrdersCrossingDensity](proofs/cyclic-orders/OrdersCrossingDensity.lean) converts uniform plane averages to counting measure in the frequency coordinate. [OrdersCrossingDifference](proofs/cyclic-orders/OrdersCrossingDifference.lean) identifies the exact difference weight by Parseval in the translation variable.

### Obtain the two spectral estimates at one frequency

[OrdersCrossingTranspose](proofs/cyclic-orders/OrdersCrossingTranspose.lean) identifies the alternating Fourier coefficient with a transposed row product. [OrdersCrossingJoint](proofs/cyclic-orders/OrdersCrossingJoint.lean) bounds the joint energy below by the eighth power of the original weighted row energy, for arbitrary bounded complex rows.

### Lower bound the common spectral energy by the signed correlation

[OrdersCrossingPairing](proofs/cyclic-orders/OrdersCrossingPairing.lean) uses the nonnegative spectrum of the genuine derivative in the second direction. [OrdersCrossingParameters](proofs/cyclic-orders/OrdersCrossingParameters.lean) gives the sixteenth-power bound with all other labels averaged.

### Evaluate the joint energy at the original derivative pairing

[OrdersCrossingDirections](proofs/cyclic-orders/OrdersCrossingDirections.lean) puts the distinguished clock in the first row coordinate with the correct conjugation. [OrdersCrossingOriginal](proofs/cyclic-orders/OrdersCrossingOriginal.lean) lower bounds the joint energy for an arbitrary bounded test paired with the full derivative average.

### Retain two large coefficients at the same frequency

[OrdersCrossingHits](proofs/cyclic-orders/OrdersCrossingHits.lean) tests the shifted product and a transposed product simultaneously at independent uniform parameters. [OrdersCrossingHitWeight](proofs/cyclic-orders/OrdersCrossingHitWeight.lean) bounds the discarded weight by Parseval and retains at least half the sixteenth power of the original signed pairing. Both statements are uniform in the number of directions.

### Expose a pair of public columns

[OrdersCrossingBlend](proofs/cyclic-orders/OrdersCrossingBlend.lean) expands the transposed row into products of public entries with total absolute coefficient mass at most one. [OrdersCrossingPublic](proofs/cyclic-orders/OrdersCrossingPublic.lean) recovers a pair above the same threshold for every simultaneous hit, without a loss depending on the list size.

### Filter using a uniform field modulation

[OrdersCrossingWindow](proofs/cyclic-orders/OrdersCrossingWindow.lean) computes the multiplier of a modulated progression on a bounded row. [OrdersCrossingOrthogonal](proofs/cyclic-orders/OrdersCrossingOrthogonal.lean) determines its exact mean square by orthogonality whenever the progression indices are distinct.

### Count offsets preserving the selected coefficient

[OrdersCrossingBand](proofs/cyclic-orders/OrdersCrossingBand.lean) gives a lower bound of one half for the multiplier on an interval. [OrdersCrossingBandSize](proofs/cyclic-orders/OrdersCrossingBandSize.lean) counts that interval in the original cyclic group, including the zero offset.

### Isolate a large coefficient with one sampling law

[OrdersCrossingOffset](proofs/cyclic-orders/OrdersCrossingOffset.lean) controls the energy outside the target at every fixed offset. [OrdersCrossingIsolation](proofs/cyclic-orders/OrdersCrossingIsolation.lean) keeps at least half the target magnitude and bounds the remaining energy for a proportion at least one over thirty-two times the progression length in the uniform seed space.

### Read the isolated coefficient against a disk

[OrdersCrossingResponse](proofs/cyclic-orders/OrdersCrossingResponse.lean) proves the uniform spectral error bound by Cauchy and Parseval. [OrdersCrossingWitness](proofs/cyclic-orders/OrdersCrossingWitness.lean) gives the two inequalities that turn a large coefficient into a large score and recover the same coefficient after mixing the entries.

### Estimate all complex scores on one progression

[OrdersCrossingSample](proofs/cyclic-orders/OrdersCrossingSample.lean) transfers the variance bound to disk-valued samples. [OrdersCrossingCommon](proofs/cyclic-orders/OrdersCrossingCommon.lean) uses this to control every score simultaneously for at least half the seeds.

### Align complex scores by normalized powers

[OrdersCrossingWeights](proofs/cyclic-orders/OrdersCrossingWeights.lean) constructs coefficients of total absolute mass at most one directly from complex scores. [OrdersCrossingGain](proofs/cyclic-orders/OrdersCrossingGain.lean) bounds the resulting pairing below when one score doubles the cutoff and the powers separate the two levels.

### Preserve the selected frequency after empirical mixing

[OrdersCrossingMixture](proofs/cyclic-orders/OrdersCrossingMixture.lean) transfers uniform score error to the true pairing at no additional cost. [OrdersCrossingEmpirical](proofs/cyclic-orders/OrdersCrossingEmpirical.lean) gives a bounded public mixture retaining a large coefficient at the same frequency on the good sampling events.

### Average over the common filter and sampling choices

[OrdersCrossingTuning](proofs/cyclic-orders/OrdersCrossingTuning.lean) lists the numerical requirements for the empirical estimate and combines the good scores. [OrdersCrossingSeeds](proofs/cyclic-orders/OrdersCrossingSeeds.lean) gives a mean squared Fourier lower bound for every frequency shared by the row and some public entry. All frequencies use the same law.

### Integrate the public response at the actual derivative frequencies

[OrdersCrossingDraw](proofs/cyclic-orders/OrdersCrossingDraw.lean) averages the public response over one set of parameters for every shifted row. [OrdersCrossingIntegrated](proofs/cyclic-orders/OrdersCrossingIntegrated.lean) sums the estimate against the true derivative spectrum, weighted by the fraction of simultaneous hits.

### Recover a signed test on the full derivative product

[OrdersCrossingRecenter](proofs/cyclic-orders/OrdersCrossingRecenter.lean) turns the retained row energy back into a signed pairing using a common shift. [OrdersCrossingUpdate](proofs/cyclic-orders/OrdersCrossingUpdate.lean) fixes all numerical parameters after averaging over every direction of the original bounded test.

### Move the private coefficients off the next direction

[OrdersCrossingNext](proofs/cyclic-orders/OrdersCrossingNext.lean) writes the new coefficients and verifies their total absolute mass. [OrdersCrossingNextRows](proofs/cyclic-orders/OrdersCrossingNextRows.lean) gives the exchanged row representation of the updated test, bounded on the full product, with at most twice the old list length in bits.

### Reindex the directions while keeping the exact signed pairing

[OrdersCrossingPermute](proofs/cyclic-orders/OrdersCrossingPermute.lean) proves permutation invariance of the genuine derivative by reindexing its vertices. [OrdersCrossingExchange](proofs/cyclic-orders/OrdersCrossingExchange.lean) puts the new pivot first and permits any permutation of the remaining directions without changing correlation.

### Iterate on bounded test lists of fixed arity

[OrdersCrossingLists](proofs/cyclic-orders/OrdersCrossingLists.lean) records the coefficient budget and the representation that omits the pivot. [OrdersCrossingMove](proofs/cyclic-orders/OrdersCrossingMove.lean) moves to a new pivot with any specified ordering of the remaining directions and proves the signed lower bound for the resulting list.

### Choose filter, sample and power parameters explicitly

[OrdersCrossingSeparation](proofs/cyclic-orders/OrdersCrossingSeparation.lean) bounds the amplification exponent by a product of the bit budget and the reciprocal cutoff. [OrdersCrossingLengths](proofs/cyclic-orders/OrdersCrossingLengths.lean) supplies both progression lengths and the exact error tolerance at dyadic input scales.

### Bound the signed loss independently of the list size

[OrdersCrossingCost](proofs/cyclic-orders/OrdersCrossingCost.lean) computes the one-step exponent as 144m + 58 at input correlation at least two to the power minus m. [OrdersCrossingDyadic](proofs/cyclic-orders/OrdersCrossingDyadic.lean) uses the explicit lengths and power to obtain the next bounded list with that signed correlation.

### Control the change in normalized weights

[OrdersCrossingBiasChange](proofs/cyclic-orders/OrdersCrossingBiasChange.lean) controls the relative change of the powers. [OrdersCrossingShareChange](proofs/cyclic-orders/OrdersCrossingShareChange.lean) clears the two denominators symmetrically and obtains a total absolute change bounded by four times the exponent times the maximum score error.

### Propagate uniform entry errors through the mixture

[OrdersCrossingAlignedChange](proofs/cyclic-orders/OrdersCrossingAlignedChange.lean) controls the change in the complex coefficients by the largest score error. [OrdersCrossingCombineChange](proofs/cyclic-orders/OrdersCrossingCombineChange.lean) transfers these bounds to the mixture and to the coefficients after multiplying by the conjugate of the value at the chosen shift.

### Restrict the comparison to the sampled arguments

[OrdersCrossingSites](proofs/cyclic-orders/OrdersCrossingSites.lean) bounds the effect of changes at the shifted inputs and sampled columns. [OrdersCrossingScoreChange](proofs/cyclic-orders/OrdersCrossingScoreChange.lean) compares all new scores using the same numerical sites for both inputs.

### Control coefficients from sampled columns and a fixed shift

[OrdersCrossingAnchor](proofs/cyclic-orders/OrdersCrossingAnchor.lean) bounds the total change of the new coefficients using only the numerical sample sites and the shift. [OrdersCrossingColumnChange](proofs/cyclic-orders/OrdersCrossingColumnChange.lean) reduces each column and row comparison to values of the old table and coefficients.

### Track the coordinates used by the original coefficients

[OrdersCrossingPullback](proofs/cyclic-orders/OrdersCrossingPullback.lean) proves that following a call to the preceding test fixes another tail coordinate under cyclic reordering. [OrdersCrossingEntries](proofs/cyclic-orders/OrdersCrossingEntries.lean) transfers the public error to the full test once all tail coordinates agree.

### Identify every argument of the preceding list

[OrdersCrossingCalls](proofs/cyclic-orders/OrdersCrossingCalls.lean) counts the calls to public entries and the old mixture and records the extra fixed coordinate in every mixture call. [OrdersCrossingRequests](proofs/cyclic-orders/OrdersCrossingRequests.lean) translates bounds at these sites to the column and row comparisons.

### Reduce the number of required coordinate equalities

[OrdersCrossingTurn](proofs/cyclic-orders/OrdersCrossingTurn.lean) controls a cyclic exchange from the preceding entries and sampled mixture values. [OrdersCrossingTracks](proofs/cyclic-orders/OrdersCrossingTracks.lean) propagates the joint comparison of public entries and the full test with one fewer coordinate equality, at a cost linear in the power.

### Carry the sampled comparison through the recorded choices

[OrdersCrossingHistory](proofs/cyclic-orders/OrdersCrossingHistory.lean) defines the comparisons, required group size and total sensitivity for a sequence of exchanges. [OrdersCrossingPropagate](proofs/cyclic-orders/OrdersCrossingPropagate.lean) propagates one comparison through arbitrary later choices at the signed scale.

### Eliminate dependence on the original private choices

[OrdersCrossingIterate](proofs/cyclic-orders/OrdersCrossingIterate.lean) iterates the signed update at arbitrary arity while recording the choices. [OrdersCrossingEliminate](proofs/cyclic-orders/OrdersCrossingEliminate.lean) bounds output variation purely by the change in the original public values on the sampled arguments. Equal sampled values give equal outputs.

### Apply the sweep to a single private index

[OrdersCrossingChosen](proofs/cyclic-orders/OrdersCrossingChosen.lean) realizes an arbitrary choice depending on the tail by coefficients supported at one index. [OrdersCrossingPrivateIndex](proofs/cyclic-orders/OrdersCrossingPrivateIndex.lean) removes this choice from the variation estimate while retaining a signed pairing with the original derivative.

### Start the sweep on the graph selected from the original norm

[OrdersCrossingPublicInput](proofs/cyclic-orders/OrdersCrossingPublicInput.lean) removes the privately chosen vertex indices from the final comparison. [OrdersCrossingSelected](proofs/cyclic-orders/OrdersCrossingSelected.lean) selects the graph before the list and sparse comparison at every order. Construction of such a comparison and the geometric realization of the public samples remain separate inputs.

### Bound the scale after a single update

[OrdersCrossingScale](proofs/cyclic-orders/OrdersCrossingScale.lean) controls the signed correlation exponent, bit count and sample length. [OrdersCrossingSensitivity](proofs/cyclic-orders/OrdersCrossingSensitivity.lean) bounds the weight exponent and total sensitivity by powers of two with linear exponents.

### Bound all iterations at the original scale

[OrdersCrossingRates](proofs/cyclic-orders/OrdersCrossingRates.lean) gives the loss, sensitivity and required group size for any fixed number of updates. [OrdersCrossingPublicRate](proofs/cyclic-orders/OrdersCrossingPublicRate.lean) applies the bounds to the original public corners with one explicit constant depending only on arity and the input budget.

### Transfer the sampled estimate to a single orbit

[OrdersCrossingCutoff](proofs/cyclic-orders/OrdersCrossingCutoff.lean) applies the comparison with a common cutoff that can vanish. [OrdersCrossingShared](proofs/cyclic-orders/OrdersCrossingShared.lean) transfers a shared observation of the relevant public entries to the test and its conjugate on the same orbit. This preserves the original dimension and exact period.

### Convert a sparse comparison and common orbit to a readout

[OrdersCrossingReadout](proofs/cyclic-orders/OrdersCrossingReadout.lean) transfers the common orbit to the signed test at the stated dimension. [OrdersCrossingOffer](proofs/cyclic-orders/OrdersCrossingOffer.lean) makes the sparse comparison and joint orbit explicit and leaves all private choices and proper factors free of geometric conditions.

### Reduce the joint conclusion to the public comparison

[OrdersCrossingCriterion](proofs/cyclic-orders/OrdersCrossingCriterion.lean) absorbs the prime thresholds at any fixed power scale. [OrdersCrossingCombined](proofs/cyclic-orders/OrdersCrossingCombined.lean) passes this sufficient condition to the single witness with both metric bounds and least period. It requires the comparison and common observation at the indicated arities.

### Compare vertices before taking powers or products

[OrdersCrossingPowerContinuity](proofs/cyclic-orders/OrdersCrossingPowerContinuity.lean) retains the inverse harmonic in the argument of each public entry. [OrdersCrossingCornerChange](proofs/cyclic-orders/OrdersCrossingCornerChange.lean) then bounds every corner product by the same entry error times twice the harmonic and the number of vertices.

### Transfer raw vertex observations to all corner products

[OrdersCrossingSharedMap](proofs/cyclic-orders/OrdersCrossingSharedMap.lean) transfers a shared orbit under uniform changes of the table. [OrdersCrossingVertexTable](proofs/cyclic-orders/OrdersCrossingVertexTable.lean) applies this to the public vertex evaluations with the exact inverse harmonic and no increase in dimension.

### Require geometry only at the raw public arguments

[OrdersCrossingRaw](proofs/cyclic-orders/OrdersCrossingRaw.lean) prices the powers and vertex products inside the common orbit. [OrdersCrossingRawSignal](proofs/cyclic-orders/OrdersCrossingRawSignal.lean) states the resulting sufficient condition at a fixed power scale. It retains the graph, comparison and common vertex observations as explicit inputs.

### Track a common diagonal through integer offsets

[OrdersCrossingOffsets](proofs/cyclic-orders/OrdersCrossingOffsets.lean) bounds multiples and sums of listed generators in the same progression. [OrdersCrossingAlong](proofs/cyclic-orders/OrdersCrossingAlong.lean) records which arguments stay fixed and which move with the common slope when undoing a change of pivot.

### Enclose every sampled point in one progression

[OrdersCrossingSources](proofs/cyclic-orders/OrdersCrossingSources.lean) lists the seven generators used by one update, independently of the number of samples. [OrdersCrossingCallBox](proofs/cyclic-orders/OrdersCrossingCallBox.lean) preserves the common diagonal slope with at most three extra bits for each coefficient.

### Bound the offsets of the entire sampled history

[OrdersCrossingGenerators](proofs/cyclic-orders/OrdersCrossingGenerators.lean) gives a linear bound in the number of pivots on the generators used across all samples. [OrdersCrossingAllCalls](proofs/cyclic-orders/OrdersCrossingAllCalls.lean) reduces every call on a translated diagonal to a simultaneous comparison in one common box with three additional bits per pivot.

### Enclose the raw vertex evaluations on one diagonal

[OrdersCrossingCommonGenerators](proofs/cyclic-orders/OrdersCrossingCommonGenerators.lean) bounds the generator count by the arity alone. [OrdersCrossingVertexLines](proofs/cyclic-orders/OrdersCrossingVertexLines.lean) treats masks and both clock endpoints before applying the inverse harmonic.

### Replace all sampled histories by a common array hypothesis

[OrdersCrossingArrayCalls](proofs/cyclic-orders/OrdersCrossingArrayCalls.lean) applies the bound on sampled calls to both public endpoints. [OrdersCrossingArrayOrbit](proofs/cyclic-orders/OrdersCrossingArrayOrbit.lean) shows that a single orbit observing the public entries over the specified box suffices for the joint readout criterion.

### Replace long sample axes by signed digits

[OrdersCrossingRadix](proofs/cyclic-orders/OrdersCrossingRadix.lean) splits a signed coefficient with both endpoints included. [OrdersCrossingRadixBox](proofs/cyclic-orders/OrdersCrossingRadixBox.lean) expands each generator into short axes shared by all the offset comparisons, preserving the moving slope.

### Reduce all numerical samples to a linear number of digit axes

[OrdersCrossingDigits](proofs/cyclic-orders/OrdersCrossingDigits.lean) bounds the total number of short axes at fixed arity. [OrdersCrossingDigitArrays](proofs/cyclic-orders/OrdersCrossingDigitArrays.lean) transfers a common orbit for all short digits to the original comparison with the same dimension, heights and sensitivity.

## Filtered arrays and polynomial lifts

### Count coefficient coordinates at each filtration level

[OrdersArrayLiftLayers](proofs/cyclic-orders/OrdersArrayLiftLayers.lean) counts degree-indexed coordinates using multisets, with repetitions permitted. [OrdersArrayLiftProfile](proofs/cyclic-orders/OrdersArrayLiftProfile.lean) shows that linear growth in the number of sample axes preserves the required dimension exponent at each level under the given bounds on the original layers.

### Match the dimension count to ordinary polynomial coefficients

[OrdersArrayLiftIndex](proofs/cyclic-orders/OrdersArrayLiftIndex.lean) encodes a letter and an ordinary exponent vector by the multiset of its variables. [OrdersArrayLiftIndexCount](proofs/cyclic-orders/OrdersArrayLiftIndexCount.lean) proves bijectivity and the layer bound directly for those coefficient indices.

### Close polynomial families under the group operations

[OrdersArrayLiftDegree](proofs/cyclic-orders/OrdersArrayLiftDegree.lean) bounds ordinary polynomial operations in the sample variables. [OrdersArrayLiftProduct](proofs/cyclic-orders/OrdersArrayLiftProduct.lean) applies the original model's graded substitution laws to pointwise products and inverses.

### Realize polynomial sample maps as a subgroup

[OrdersArrayLiftSubgroup](proofs/cyclic-orders/OrdersArrayLiftSubgroup.lean) constructs the pointwise subgroup with an evaluation homomorphism at each sample and a common section. [OrdersArrayLiftCoordinate](proofs/cyclic-orders/OrdersArrayLiftCoordinate.lean) proves that its coordinate polynomials are unique and retain the degree bounds.

### Construct the coefficient chart in both directions

[OrdersArrayLiftExtract](proofs/cyclic-orders/OrdersArrayLiftExtract.lean) shows that vanishing outside the allowed degrees makes the recorded coefficients injective. [OrdersArrayLiftRebuild](proofs/cyclic-orders/OrdersArrayLiftRebuild.lean) reconstructs each admissible polynomial family and proves the chart is bijective.

### Track the filtration of the polynomial family

[OrdersArrayLiftDepth](proofs/cyclic-orders/OrdersArrayLiftDepth.lean) relates the available weight to the degree of each sample polynomial. [OrdersArrayLiftFiltered](proofs/cyclic-orders/OrdersArrayLiftFiltered.lean) proves closure under products and inverses and places the mixed error at the sum of the input levels.

### Prove the commutator law for the coefficient filtration

[OrdersArrayLiftTranslate](proofs/cyclic-orders/OrdersArrayLiftTranslate.lean) tracks differences under a common right translation. [OrdersArrayLiftCommutator](proofs/cyclic-orders/OrdersArrayLiftCommutator.lean) places commutators at the sum of the two levels and proves vanishing past the original step.

### Identify the coefficient weights with the filtration

[OrdersArrayLiftSupport](proofs/cyclic-orders/OrdersArrayLiftSupport.lean) describes the degree constraint by vanishing of individual polynomial coefficients. [OrdersArrayLiftLevel](proofs/cyclic-orders/OrdersArrayLiftLevel.lean) proves that the corresponding level in the sample group is the coordinate subspace obtained by setting all lower weights to zero.

### Transport the sample group to sorted coefficient coordinates

[OrdersArrayLiftOrder](proofs/cyclic-orders/OrdersArrayLiftOrder.lean) orders the coefficient indices by remaining weight. [OrdersArrayLiftRaw](proofs/cyclic-orders/OrdersArrayLiftRaw.lean) transports multiplication to the resulting real vector and proves associativity and the evaluation identities.

### Evaluate coefficient axes and read their sorted positions

[OrdersArrayLiftAxis](proofs/cyclic-orders/OrdersArrayLiftAxis.lean) shows that each axis evaluates to one original axis times the indicated monomial and proves the additive axis law. [OrdersArrayLiftLookup](proofs/cyclic-orders/OrdersArrayLiftLookup.lean) reads every admissible coefficient and verifies the two identity laws.

### Retain the quadratic chart from the order four argument

[OrdersSeedQuadratic](proofs/cyclic-orders/OrdersSeedQuadratic.lean) extracts the actual weighted quadratic phase after undoing the dilation. [OrdersSeedBand](proofs/cyclic-orders/OrdersSeedBand.lean) obtains it from the relative Fourier band with quadratic chart width and linear bit cost. This keeps the affine input visible for reuse at later sample positions.

### Retain both active charts in the real inverse theorem

[OrdersSeedFactors](proofs/cyclic-orders/OrdersSeedFactors.lean) records the product of a shifted guarded cubic and a quadratic, with a possible conjugation for complex inputs. [OrdersSeedReal](proofs/cyclic-orders/OrdersSeedReal.lean) extracts the actual product at the measured scale, retaining the linear cubic width and the quadratic width bound separately.

### Keep both chart widths at every prime scale

[OrdersSeedComplex](proofs/cyclic-orders/OrdersSeedComplex.lean) passes the guarded factors to complex inputs by a single choice of conjugation. [OrdersSeedPrime](proofs/cyclic-orders/OrdersSeedPrime.lean) removes the eighth power restriction. The large prime threshold is uniform in the signal. This gives the actual analytic factors before constructing a profiled model.

### Recover grid addresses by exact lifted rows

[OrdersPlacementCell](proofs/cyclic-orders/OrdersPlacementCell.lean) writes a floor as an integer row on lifted clocks plus one integer correction. The fractional part testing the boundary is unchanged. [OrdersPlacementStability](proofs/cyclic-orders/OrdersPlacementStability.lean) proves that sufficiently close lifts give exactly the same correction away from this boundary, independently of the size of the original row.

### Keep lifted grid inputs bounded and additive modulo integers

[OrdersPlacementCenter](proofs/cyclic-orders/OrdersPlacementCenter.lean) gives a bounded centered lift and integer correction for every row. [OrdersPlacementClocks](proofs/cyclic-orders/OrdersPlacementClocks.lean) proves that the full list is additive modulo the integer lattice. The number of inputs increases by two per row, independently of the sizes of the coefficients.

### Substitute exact grid addresses before comparing observations

[OrdersPlacementRead](proofs/cyclic-orders/OrdersPlacementRead.lean) gives a single linear map on the bounded lifts, valid on every input without a boundary condition. [OrdersPlacementGuard](proofs/cyclic-orders/OrdersPlacementGuard.lean) proves stability of the lifted inputs on guarded pairs. A fixed numerical input needs no boundary assumption. The estimate applies before the linear map, whose coefficients need not be small.

### Transfer a signed estimate from the original product measure

[OrdersEndpointMasked](proofs/cyclic-orders/OrdersEndpointMasked.lean) derives the asymmetric block bound from estimates on the cutoff and the masked scalar on one orbit. [OrdersEndpointLoss](proofs/cyclic-orders/OrdersEndpointLoss.lean) transfers the signed pairing through a mean approximation and bounds the cost of arbitrary behavior on the exceptional set.

### Reduce all orders directly to signed public scores

[OrdersEndpointPublic](proofs/cyclic-orders/OrdersEndpointPublic.lean) allows an exceptional set under the original product law. The conjugate disk is inserted in the unbarred pairing. [OrdersEndpointCriterion](proofs/cyclic-orders/OrdersEndpointCriterion.lean) gives the conditional reduction to the simultaneous inverse theorem at all orders. For order five only the score in four slots is required. No small dictionary for an arbitrary grid table is assumed.

### Apply the scalar sheet to the selected frequency in integer units

[OrdersHeightRepresentative](proofs/cyclic-orders/OrdersHeightRepresentative.lean) clears the common denominator in real line identities for the chosen graph. [OrdersHeightSelected](proofs/cyclic-orders/OrdersHeightSelected.lean) applies the scalar sheet theorem to the same frequency without dividing by the prime. It retains the mass bound on the restricted domain. Converting the resulting sheet to genuine coordinates requires further arguments.

### Count the mixed terms in the selected scalar sheet

[OrdersHeightWidths](proofs/cyclic-orders/OrdersHeightWidths.lean) counts both sets of opposite outputs and all unary lift lists, including a clock and a constant. [OrdersHeightCubic](proofs/cyclic-orders/OrdersHeightCubic.lean) bounds the sum of the top width, the word width, the mixed width and the square of the total opposite width by a constant times the cube of the original bit scale.

### Keep spanning vectors short under an unbounded real shear

[OrdersHeightShear](proofs/cyclic-orders/OrdersHeightShear.lean) subtracts the nearest integer in the first block and retains the original lower coordinates. [OrdersHeightSpan](proofs/cyclic-orders/OrdersHeightSpan.lean) proves that the resulting vectors and the unit axes span whenever the short vectors of the lower subgroup do. The radius can be kept unchanged once it is at least one.

### Subtract old completions before restricting the lattice

[OrdersHeightFiber](proofs/cyclic-orders/OrdersHeightFiber.lean) freezes the nuisance coordinates on a large fiber and subtracts one of its original points. [OrdersHeightDifferences](proofs/cyclic-orders/OrdersHeightDifferences.lean) proves the count and radius bound for distinct relations in the restricted subgroup. The input relations themselves need only belong to the original subgroup.

### Count sums over independent completion choices

[OrdersHeightIndependent](proofs/cyclic-orders/OrdersHeightIndependent.lean) uses a single linear map to distinguish sums and counts the full product of choices. [OrdersHeightProduct](proofs/cyclic-orders/OrdersHeightProduct.lean) combines that count with freezing and subtraction, retaining the loss from each label set separately. No common intersection of the original sets is assumed.

### Preserve the power of the prime in the count of short relations

[OrdersHeightPower](proofs/cyclic-orders/OrdersHeightPower.lean) bounds the total loss from the completion sizes and the tags by the squared opposite width. [OrdersHeightPacking](proofs/cyclic-orders/OrdersHeightPacking.lean) obtains the corresponding set of distinct short relations under the stated projection and density assumptions. The covolume comparison is a separate step.

### Preserve weighted degree under polynomial multiplication

[OrdersArrayLiftWord](proofs/cyclic-orders/OrdersArrayLiftWord.lean) charges the ordinary sample degree against the remaining weighted degree. [OrdersArrayLiftConvolution](proofs/cyclic-orders/OrdersArrayLiftConvolution.lean) checks each split of a monomial exponent and proves closure under multiplication.

### Substitute coefficient polynomials into the mixed law

[OrdersArrayLiftInputs](proofs/cyclic-orders/OrdersArrayLiftInputs.lean) assigns the exact remaining weights to both input vectors. [OrdersArrayLiftSubstitute](proofs/cyclic-orders/OrdersArrayLiftSubstitute.lean) constructs the resulting polynomial for each mixed expression in the original group law.

### Prove the weighted law for sample coefficients

[OrdersArrayLiftJoin](proofs/cyclic-orders/OrdersArrayLiftJoin.lean) verifies the actual weighted multiplication law in coefficient coordinates. [OrdersArrayLiftTransport](proofs/cyclic-orders/OrdersArrayLiftTransport.lean) transports the operations to ordered coordinates and proves the projection and elementary axis formulas under the explicit lattice closure hypothesis.

### Derive lattice closure from integer coordinate formulas

[OrdersArrayLiftIntegral](proofs/cyclic-orders/OrdersArrayLiftIntegral.lean) proves that ordinary integer coefficients are preserved under sums and multiplication. [OrdersArrayLiftIntegerLaw](proofs/cyclic-orders/OrdersArrayLiftIntegerLaw.lean) applies these facts to obtain closure of the coefficient lattice for a model whose multiplication has integer coordinate formulas.

### Preserve elementary commutators and both unit heights

[OrdersArrayLiftFactors](proofs/cyclic-orders/OrdersArrayLiftFactors.lean) identifies the exponent and weight of a product of two sample monomials. [OrdersArrayLiftHeight](proofs/cyclic-orders/OrdersArrayLiftHeight.lean) proves that signed elementary commutators pass to the coefficient model and obtains both unit heights and realization under the stated input laws.

### Retain both guarded charts through finite transfer

[OrdersSeedBlock](proofs/cyclic-orders/OrdersSeedBlock.lean) obtains the actual translated cutoff and the signed chart factors before constructing the geometric model, with a freely increased auxiliary prime threshold. [OrdersSeedFinite](proofs/cyclic-orders/OrdersSeedFinite.lean) handles every modulus by adding the single character case. The correlation threshold and both chart widths are uniform in the modulus.

### Preserve the lattice and filtration at integer samples

[OrdersArrayLiftEvaluation](proofs/cyclic-orders/OrdersArrayLiftEvaluation.lean) controls the monomial multiplying each elementary axis. [OrdersArrayLiftHom](proofs/cyclic-orders/OrdersArrayLiftHom.lean) constructs a lattice-preserving filtered homomorphism to the original group at each integer sample.

### Control both distances uniformly in the integer samples

[OrdersArrayLiftWordMap](proofs/cyclic-orders/OrdersArrayLiftWordMap.lean) transfers elementary axis estimates to the two quotient distances. [OrdersArrayLiftSampleDistance](proofs/cyclic-orders/OrdersArrayLiftSampleDistance.lean) applies the estimates to the sample evaluation maps with only the step, sample radius and coefficient dimension entering the cost.

### Round the polynomial coefficients one layer at a time

[OrdersArrayLiftRound](proofs/cyclic-orders/OrdersArrayLiftRound.lean) rounds ordinary coefficients without expanding the support and gives integral values at all integer arguments. [OrdersArrayLiftReduce](proofs/cyclic-orders/OrdersArrayLiftReduce.lean) assembles a correction at the specified weight and bounds the residual coefficients by one half.

### Normalize the polynomial at the live origin

[OrdersArrayLiftCorrection](proofs/cyclic-orders/OrdersArrayLiftCorrection.lean) applies integer corrections in increasing order of weight while preserving earlier layers. [OrdersArrayLiftOrigin](proofs/cyclic-orders/OrdersArrayLiftOrigin.lean) normalizes the origin to zero and proves recovery modulo the original lattice on all integer samples.

### Track total degree in the live and sample parameters

[OrdersArrayLiftLive](proofs/cyclic-orders/OrdersArrayLiftLive.lean) controls the degree left for the live variable after fixing a sample exponent. [OrdersArrayLiftJoint](proofs/cyclic-orders/OrdersArrayLiftJoint.lean) applies the resulting grading to the original group law and the fixed sample corrections.

### Remove the highest pure sample terms

[OrdersArrayLiftDrop](proofs/cyclic-orders/OrdersArrayLiftDrop.lean) proves that the sample degree drops at a normalized live origin. [OrdersArrayLiftGauge](proofs/cyclic-orders/OrdersArrayLiftGauge.lean) gives the common bounded translation recovering all the integer sample cosets and the exact degree bound for the normalized coordinates.

### Recover the integer samples from a single polynomial curve

[OrdersArrayLiftCurve](proofs/cyclic-orders/OrdersArrayLiftCurve.lean) verifies the live degree at each coefficient slot and proves exact evaluation of the centered curve. [OrdersArrayLiftRecovery](proofs/cyclic-orders/OrdersArrayLiftRecovery.lean) recovers all the original cosets. For an integral polynomial law with signed elementary commutators the model carrying the curve is realized and has both unit heights. Periodization is a separate step.

### Transport a generator across one factor

[OrdersArrayLiftDisplacement](proofs/cyclic-orders/OrdersArrayLiftDisplacement.lean) uses explicit chains of elementary generators and proves the strict weight increase in a nonzero commutator. [OrdersArrayLiftSwap](proofs/cyclic-orders/OrdersArrayLiftSwap.lean) bounds the extra cost of one swap by the cost of moving the higher letter through the shorter prefix.

### Bound left translation on word generators

[OrdersArrayLiftPrefix](proofs/cyclic-orders/OrdersArrayLiftPrefix.lean) proves a bound linear in the prefix length for each fixed remaining weight. [OrdersArrayLiftGenerator](proofs/cyclic-orders/OrdersArrayLiftGenerator.lean) iterates this estimate by weight. Left translation by a vector in the coordinate box of radius R takes a generator of cost t to a word of cost at most (1+dR) to the power of the step times t.

### Control the metric cost at each sample site

[OrdersArrayLiftLeftWord](proofs/cyclic-orders/OrdersArrayLiftLeftWord.lean) controls both directions of the transported word and keeps the final lattice correction free. [OrdersArrayLiftReadSite](proofs/cyclic-orders/OrdersArrayLiftReadSite.lean) combines this estimate with the cost of evaluation. Neither bound depends on how many sites are requested.

### Bound the left correction on each sample box

[OrdersArrayLiftSupportCount](proofs/cyclic-orders/OrdersArrayLiftSupportCount.lean) counts the possible monomials in a bounded degree polynomial. [OrdersArrayLiftBox](proofs/cyclic-orders/OrdersArrayLiftBox.lean) uses the coefficient bound from rounding to control every coordinate of the correcting translation uniformly on the box.

### Recover every box from the same curve in both metrics

[OrdersArrayLiftCost](proofs/cyclic-orders/OrdersArrayLiftCost.lean) gives a uniform estimate for the corrected evaluation at arbitrary points. [OrdersArrayLiftMetricCurve](proofs/cyclic-orders/OrdersArrayLiftMetricCurve.lean) applies it to the original samples. Under the integer law and signed axis hypotheses the curve has a realized model of the same step and both unit heights. The curve works simultaneously for every box radius. This gives a free polynomial curve before periodization.

### Keep the correction cost within the linear exponent

[OrdersArrayLiftDyadic](proofs/cyclic-orders/OrdersArrayLiftDyadic.lean) tracks explicit exponents for fixed arithmetic operations. [OrdersArrayLiftBoxRate](proofs/cyclic-orders/OrdersArrayLiftBoxRate.lean) bounds the translation on a box of radius two to the n with at most A times n axes.

### Transfer the cumulative layer bounds to the ordered model

[OrdersArrayLiftModelProfile](proofs/cyclic-orders/OrdersArrayLiftModelProfile.lean) identifies the coordinates of each layer of the ordered model with precisely the eligible coefficients. [OrdersArrayLiftSiteRate](proofs/cyclic-orders/OrdersArrayLiftSiteRate.lean) bounds the cost on all integer sample sites with an exponent linear in the bit scale, including the dimension factor for the chain metric.

### Observe an entire sampled family on a profiled curve

[OrdersArrayLiftUniform](proofs/cyclic-orders/OrdersArrayLiftUniform.lean) gives one explicit linear bit bound for both distances. [OrdersArrayLiftBundle](proofs/cyclic-orders/OrdersArrayLiftBundle.lean) realizes a free polynomial curve for any joint family in an ordered model with integer polynomial law and signed elementary commutators. The conclusion keeps both unit heights, the step and the cumulative layer bounds. Periodization is separate.

## Guarded phases and changes of coordinates

### Count the proper monomials for a guarded phase

[OrdersShearFaces](proofs/cyclic-orders/OrdersShearFaces.lean) indexes square-free slot monomials by an optional variable in each slot. [OrdersShearCount](proofs/cyclic-orders/OrdersShearCount.lean) bounds every cumulative layer by the correct power of the width. The top layer has at most one coordinate. These are counts for the proposed shear terms before adding translation axes.

### Translate multilinear coefficients by independent slot shifts

[OrdersShearEntry](proofs/cyclic-orders/OrdersShearEntry.lean) derives the transition rule for one variable in a slot. [OrdersShearShift](proofs/cyclic-orders/OrdersShearShift.lean) multiplies these rules over slots to obtain the translation action on all coefficient arrays.

### Remove the full multilinear terms by differencing

[OrdersShearErase](proofs/cyclic-orders/OrdersShearErase.lean) identifies the weight increase of a nonzero translation entry with its number of deleted variables. [OrdersShearProper](proofs/cyclic-orders/OrdersShearProper.lean) shows that every translation difference has zero full coefficients and that the remaining coefficient space is stable under translation.

### Form the shear group and the tensor homomorphism

[OrdersShearGroup](proofs/cyclic-orders/OrdersShearGroup.lean) proves the composition and inverse laws for shifts with proper polynomial corrections. [OrdersShearDifference](proofs/cyclic-orders/OrdersShearDifference.lean) maps a shift to its difference on the original coefficient array and verifies the homomorphism law.

### Preserve integer shifts and bound the tensor remainder

[OrdersShearIntegral](proofs/cyclic-orders/OrdersShearIntegral.lean) checks integrality of translation in every coefficient. [OrdersShearLattice](proofs/cyclic-orders/OrdersShearLattice.lean) shows that the homomorphism of an integer tensor respects the subgroup of integral coordinates and records the half-unit rounding bound.

### Count higher coordinates after adding the translation axes

[OrdersShearOrder](proofs/cyclic-orders/OrdersShearOrder.lean) sorts the translations and proper shears by weight. [OrdersShearHigher](proofs/cyclic-orders/OrdersShearHigher.lean) counts the resulting cumulative layers. Only the first layer pays for translations, and the top layer has at most one coordinate when the degree is at least two.

### Account for different widths in the two guarded factors

[OrdersShearRates](proofs/cyclic-orders/OrdersShearRates.lean) counts coordinates at width at most A times a fixed power of the precision. [OrdersShearProfile](proofs/cyclic-orders/OrdersShearProfile.lean) fits the linear cubic width and the quadratic width into the same bounds at every layer of step three. These are counts of slots. The realization and decoding estimates require additional work.

### Transport the shear operation and lattice to sorted coordinates

[OrdersShearCoordinates](proofs/cyclic-orders/OrdersShearCoordinates.lean) gives the coordinate equivalence with all translations and proper monomials. [OrdersShearTransport](proofs/cyclic-orders/OrdersShearTransport.lean) proves associativity and exact agreement between the integral subgroup and the integer coordinate lattice.

### Identify each sorted generator in shear coordinates

[OrdersShearAxis](proofs/cyclic-orders/OrdersShearAxis.lean) recovers an elementary translation or a single monomial from an axis. [OrdersShearAxisLaw](proofs/cyclic-orders/OrdersShearAxisLaw.lean) proves the additive parameter law and commutativity of generators of the same type.

### Compute an elementary translation of a monomial

[OrdersShearDeletion](proofs/cyclic-orders/OrdersShearDeletion.lean) identifies the only possible additional term. [OrdersShearSingle](proofs/cyclic-orders/OrdersShearSingle.lean) gives its exact coefficient and treats the case of a missing variable. Each slot occurs at most once, so no multiplicity enters the coefficient.

### Check the sign and multiplicity of each elementary commutator

[OrdersShearMixed](proofs/cyclic-orders/OrdersShearMixed.lean) proves the exact swap and its reverse when the translation meets an occupied slot. [OrdersShearCommutator](proofs/cyclic-orders/OrdersShearCommutator.lean) treats every ordered pair of generators. The output is trivial or one signed elementary shear for all real parameters.

### Charge each changed slot once in a translation coefficient

[OrdersShearFormula](proofs/cyclic-orders/OrdersShearFormula.lean) tracks weighted polynomial degree and integral coefficient formulas together. [OrdersShearEntryWeight](proofs/cyclic-orders/OrdersShearEntryWeight.lean) uses the individual slot rules to bound a translation entry by the number of changed slots.

### Construct the raw shear model

[OrdersShearShiftWeight](proofs/cyclic-orders/OrdersShearShiftWeight.lean) bounds each term in a translated shear by the weight of its target. [OrdersShearRaw](proofs/cyclic-orders/OrdersShearRaw.lean) proves the weighted integral multiplication law and constructs the raw model for arbitrary slot number and width.

### Realize the ordered shear model with both unit heights

[OrdersShearRawHeight](proofs/cyclic-orders/OrdersShearRawHeight.lean) translates the signed commutator formulas into the raw coordinate law. [OrdersShearRealization](proofs/cyclic-orders/OrdersShearRealization.lean) proves both unit heights, realization, and the layer bounds for that same ordered model.

### Preserve integer polynomial laws through the ordered chart

[OrdersShearVectorForm](proofs/cyclic-orders/OrdersShearVectorForm.lean) verifies integral formulas for every stage of collection. [OrdersShearOrderedLaw](proofs/cyclic-orders/OrdersShearOrderedLaw.lean) proves the same for the inverse iteration. Applying the general argument to the shear model supplies the integer coefficient hypothesis of the sample construction.

### Lift guarded tensors on curves and joint arrays

[OrdersShearGrading](proofs/cyclic-orders/OrdersShearGrading.lean) controls the degree of every translation difference of a full tensor in a general grading. [OrdersShearPoint](proofs/cyclic-orders/OrdersShearPoint.lean) passes these bounds to the ordered model for both integer curves and joint sample variables. Integer input changes preserve the coset of the rounded tensor.

### Read the constant coefficient modulo the integer lattice

[OrdersShearView](proofs/cyclic-orders/OrdersShearView.lean) transfers products and lattice changes to translation and coefficient coordinates. [OrdersShearConstant](proofs/cyclic-orders/OrdersShearConstant.lean) recovers the exact tensor difference modulo an integer when the endpoint base agrees with the specified lift.

### Bound elementary changes of the base and the constant term

[OrdersShearMonomial](proofs/cyclic-orders/OrdersShearMonomial.lean) bounds a single shifted monomial using only the radius of the input box. [OrdersShearMove](proofs/cyclic-orders/OrdersShearMove.lean) applies this to forward and reverse word steps in the ordered model.

### Compare the lifted tensor phase along short word paths

[OrdersShearChain](proofs/cyclic-orders/OrdersShearChain.lean) bounds the change of the base and the constant coefficient over a path using a single enlarged box. [OrdersShearEndpoint](proofs/cyclic-orders/OrdersShearEndpoint.lean) obtains a small base displacement modulo the lattice and bounds the phase increment when the displacement agrees with the specified lifts.

### Control the variation of the rounded tensor remainder

[OrdersShearVariation](proofs/cyclic-orders/OrdersShearVariation.lean) bounds the difference of two monomial values by telescoping over slots. [OrdersShearRemainder](proofs/cyclic-orders/OrdersShearRemainder.lean) applies the estimate only to the rounding remainder so that the size of the original coefficients never enters the continuity bound.

### Bound a guarded tensor phase for every word cost

[OrdersShearPhase](proofs/cyclic-orders/OrdersShearPhase.lean) combines the integer turn from the lifted tensor with the rounding estimate. [OrdersShearGuard](proofs/cyclic-orders/OrdersShearGuard.lean) treats the carry and exact displacement cases separately, using the starting amplitude on the carry branch.

### Apply the shear estimate to repeated affine lifts

[OrdersShearMetric](proofs/cyclic-orders/OrdersShearMetric.lean) obtains both distance bounds from word paths. [OrdersShearRepeat](proofs/cyclic-orders/OrdersShearRepeat.lean) applies the original stability condition separately at each slot of the repeated input. The first failure of equality supplies the taper bound without comparing lifts across slots.

### Keep one guard for the two phase factors

[OrdersShearCommon](proofs/cyclic-orders/OrdersShearCommon.lean) bounds the loss using the common amplitude even when a single component changes its lift. [OrdersShearPairCost](proofs/cyclic-orders/OrdersShearPairCost.lean) applies this to two word paths, allowing the input tuples and the guard to depend jointly on the same parameters.

### Control the joint phase on repeated inputs

[OrdersShearPairMetric](proofs/cyclic-orders/OrdersShearPairMetric.lean) takes the two word infima and converts to the two chain distances. [OrdersShearPairRepeat](proofs/cyclic-orders/OrdersShearPairRepeat.lean) passes one joint guard on the original two tuples to a guard on all repeated slots. This uses no factorization of the amplitude.

### Identify the original quadratic and cubic phase functions

[OrdersShearTensor](proofs/cyclic-orders/OrdersShearTensor.lean) expresses the real coefficients on distinct slots. [OrdersShearForms](proofs/cyclic-orders/OrdersShearForms.lean) proves that evaluation on the repeated inputs gives the original forms exactly.

### Read both guarded factors on one ordered model

[OrdersShearProduct](proofs/cyclic-orders/OrdersShearProduct.lean) constructs the interleaved product with the original unit heights and nonexpanding projections. [OrdersShearCombined](proofs/cyclic-orders/OrdersShearCombined.lean) bounds the variation of the cubic and quadratic phase sum with a shared amplitude using a single distance on this model.

### Preserve integer formulas and signed axes in a sorted product

[OrdersShearInterleavedLaw](proofs/cyclic-orders/OrdersShearInterleavedLaw.lean) verifies the integer polynomial law and locates the support of each commutator. [OrdersShearCombinedLaw](proofs/cyclic-orders/OrdersShearCombinedLaw.lean) proves the signed axis result and applies both facts to the combined cubic and quadratic model.

### Count the cumulative layers of the combined model

[OrdersShearLayerSum](proofs/cyclic-orders/OrdersShearLayerSum.lean) transfers the width estimates to the interleaved group and bounds its total dimension. [OrdersShearTop](proofs/cyclic-orders/OrdersShearTop.lean) proves that the top layer has exactly one coordinate, even for empty input tuples.

### Identify the integral shifts in the combined group

[OrdersShearAdd](proofs/cyclic-orders/OrdersShearAdd.lean) identifies the integer shifts by projecting the tensor homomorphism onto its base. [OrdersShearJointMap](proofs/cyclic-orders/OrdersShearJointMap.lean) transports this identity to the product of the two ordered models, giving the exact return condition and invariance under changes of lifts.

### Use the original clock to enforce exact period

[OrdersShearBased](proofs/cyclic-orders/OrdersShearBased.lean) identifies cyclic lift classes with multiples of their step and detects earlier returns. [OrdersShearOrbit](proofs/cyclic-orders/OrdersShearOrbit.lean) realizes the two tuples on one linear orbit whose least period is the original modulus. The argument uses no primality assumption.

### Decode the two phases on a single profiled linear orbit

[OrdersShearGuarded](proofs/cyclic-orders/OrdersShearGuarded.lean) bounds the scalar on the exact orbit using a common guard and the original clock. [OrdersShearDecoder](proofs/cyclic-orders/OrdersShearDecoder.lean) extends the disk and records the layer bounds, both unit heights and the least period on that model. Its multiplication law has integer coefficients and its basic commutators are zero or single signed axes. The input consists of bounded additive lifts and a weight satisfying the specified joint stability estimate.

### Keep the decoder exponent linear in the precision

[OrdersShearBitCost](proofs/cyclic-orders/OrdersShearBitCost.lean) bounds the full variation estimate in terms of the two input width bounds and the guard. [OrdersShearPriced](proofs/cyclic-orders/OrdersShearPriced.lean) supplies one orbit with the specified layer counts, integer multiplication and signed axes. The logarithm of the decoder bound is linear in the precision and independent of the modulus.

### Put the two original guards on a common affine chart

[OrdersShearMultiply](proofs/cyclic-orders/OrdersShearMultiply.lean) combines the two weights with the conjugation from the cubic test. [OrdersShearAffine](proofs/cyclic-orders/OrdersShearAffine.lean) accounts for the translated cubic and the quadratic substitution while retaining affine congruences at every representative.

### Keep the actual signed phase under a common guard

[OrdersShearSigns](proofs/cyclic-orders/OrdersShearSigns.lean) negates a trilinear form by negating its first argument and proves the conjugation and product identities. [OrdersShearSigned](proofs/cyclic-orders/OrdersShearSigned.lean) applies them to the original transferred witnesses with the same width bounds, translation, cutoff and scalar.

### Center unrestricted clock coefficients without a height cost

[OrdersRebaseRows](proofs/cyclic-orders/OrdersRebaseRows.lean) rounds each entry and bounds the remaining linear map for at most two clocks. [OrdersRebaseCenter](proofs/cyclic-orders/OrdersRebaseCenter.lean) absorbs the integral part of the offsets before centering and verifies the resulting exact congruence.

### Recover the old tuple exactly from additive lifts

[OrdersRebaseAugment](proofs/cyclic-orders/OrdersRebaseAugment.lean) appends the adjusted clocks and a constant coordinate. One fixed linear map recovers every original value. [OrdersRebaseAdditive](proofs/cyclic-orders/OrdersRebaseAdditive.lean) proves the resulting tuple is additive modulo integers under the original affine class identities.

### Transfer a short displacement to the original input

[OrdersRebaseBounds](proofs/cyclic-orders/OrdersRebaseBounds.lean) bounds the enlarged input and the recovered displacement for at most two clocks. [OrdersRebaseDisplacement](proofs/cyclic-orders/OrdersRebaseDisplacement.lean) proves that a small admissible step has zero last coordinate and becomes an admissible old step when the clock difference is literal.

### Check the exact displacement and taper estimates

[OrdersRebaseExact](proofs/cyclic-orders/OrdersRebaseExact.lean) identifies all three parts of the augmented tuple and proves literal motion of the new input on the matching branch. [OrdersRebaseTaper](proofs/cyclic-orders/OrdersRebaseTaper.lean) bounds the weight variation for a taper with the stated displacement property.

### Preserve the joint guard after changing the clocks

[OrdersRebaseActive](proofs/cyclic-orders/OrdersRebaseActive.lean) handles the active branch with two copies of the same clocks. [OrdersRebaseGuard](proofs/cyclic-orders/OrdersRebaseGuard.lean) adds the inactive and large displacement cases. The variation constant grows by a factor of at most 32 independently of the unrounded slopes.

### Carry the original scalar through an affine clock change

[OrdersRebaseCommon](proofs/cyclic-orders/OrdersRebaseCommon.lean) changes the guard for a pair on any parameter set, allowing both the cyclic block and later packed shifts. [OrdersRebaseForms](proofs/cyclic-orders/OrdersRebaseForms.lean) pulls the original forms back in each slot and proves pointwise equality with the tapered signal.

### Verify the taper for the original translated block

[OrdersRebaseInterval](proofs/cyclic-orders/OrdersRebaseInterval.lean) locates the active clock and rules out a wrap for sufficiently small displacements at either endpoint. [OrdersRebaseBlock](proofs/cyclic-orders/OrdersRebaseBlock.lean) verifies the taper condition for the cutoff on all moduli, including pairs on which it vanishes.

### Base both input tuples on the original clock

[OrdersRebaseBlockClock](proofs/cyclic-orders/OrdersRebaseBlockClock.lean) verifies the translated clock congruence and its inclusion in the augmented coordinates. [OrdersRebaseBlockClass](proofs/cyclic-orders/OrdersRebaseBlockClass.lean) gives an additive lift for each translated affine class by an exact calculation at the block index.

### Recover the transferred scalar with two based tuples

[OrdersRebasePull](proofs/cyclic-orders/OrdersRebasePull.lean) rewrites the entire translated cutoff product, keeping a clock in both tuples. [OrdersRebaseRetain](proofs/cyclic-orders/OrdersRebaseRetain.lean) applies this identity to the signed prime charts transferred to every modulus of size at least sixteen. Each input gains two coordinates.

### Use the same guarded form on every finite modulus

[OrdersRebaseTiny](proofs/cyclic-orders/OrdersRebaseTiny.lean) proves a spacing bound for the original clock. [OrdersRebaseEvery](proofs/cyclic-orders/OrdersRebaseEvery.lean) realizes any bounded signal on a small modulus with zero phase forms. It gives a single statement for the fourth-order input on all finite cyclic groups.

### Control the same cutoff on all centered digits

[OrdersRebaseWindow](proofs/cyclic-orders/OrdersRebaseWindow.lean) defines a sup norm cutoff of rate eight. [OrdersRebaseWindowTaper](proofs/cyclic-orders/OrdersRebaseWindowTaper.lean) verifies the common taper condition, including the motion of the actual lifts on the support.

### Retain both centered digits and one cutoff

[OrdersRebaseDigits](proofs/cyclic-orders/OrdersRebaseDigits.lean) identifies the centered integer representatives with the scaled real lifts. [OrdersRebaseLow](proofs/cyclic-orders/OrdersRebaseLow.lean) proves that these lifts detect the zero pair and supply a common cutoff on the product with the original cyclic group, including modulus one.

### Lift the actual packed arguments on the cyclic product

[OrdersRebaseIntegerShift](proofs/cyclic-orders/OrdersRebaseIntegerShift.lean) proves congruence under arbitrary integer shifts. [OrdersRebasePackedRows](proofs/cyclic-orders/OrdersRebasePackedRows.lean) constructs the two slope columns directly from the lift at one and proves additivity modulo the lattice after the change of coordinates. The digit section itself need not preserve addition.

### Recover the input and its shifted values from the packed tuples

[OrdersRebasePackedKernel](proofs/cyclic-orders/OrdersRebasePackedKernel.lean) recovers both low clocks and the full original tuple at zero low input. The joint parameter has trivial kernel modulo the lattice. [OrdersRebasePackedGuard](proofs/cyclic-orders/OrdersRebasePackedGuard.lean) proves the common guard and the exact identity with the tapered original scalar for every joint input.

### Choose the original scalar before the low modulus

[OrdersRebaseFaithful](proofs/cyclic-orders/OrdersRebaseFaithful.lean) shows that the first packed tuple separates all inputs modulo the lattice. [OrdersRebaseFullPair](proofs/cyclic-orders/OrdersRebaseFullPair.lean) obtains a single correlated scalar on the original domain and realizes every tapered extension with two controlled widths. This step precedes the geometric extension and normalization.

### Read lattice returns of products on the input group

[OrdersRebaseRepresentatives](proofs/cyclic-orders/OrdersRebaseRepresentatives.lean) keeps real lifts of the two tuples and proves commutativity in the original group. [OrdersRebaseRepresentativePowers](proofs/cyclic-orders/OrdersRebaseRepresentativePowers.lean) proves closure under products and powers and detects lattice returns by the sum of the inputs.

### Extend the signal from all representatives at once

[OrdersRebaseJointRead](proofs/cyclic-orders/OrdersRebaseJointRead.lean) gives one decoder with the exact value at every representative of every input. [OrdersRebaseJointRate](proofs/cyclic-orders/OrdersRebaseJointRate.lean) bounds its cost by a fixed linear bit exponent, with no dependence on the number of observations.

### Detect the exact joint period on the three clocks

[OrdersRebaseTripleTime](proofs/cyclic-orders/OrdersRebaseTripleTime.lean) computes the three exponents in the product of the original domain with the low digits. [OrdersRebaseTriplePowers](proofs/cyclic-orders/OrdersRebaseTriplePowers.lean) proves the lattice return criterion and gives the actual representatives at every residue. No coprimality assumption is needed.

### Recover all shifted values on the same realized model

[OrdersRebaseClockTriple](proofs/cyclic-orders/OrdersRebaseClockTriple.lean) constructs the commuting generators with their exact lattice returns. [OrdersRebaseTripleRead](proofs/cyclic-orders/OrdersRebaseTripleRead.lean) proves exact agreement of one decoder on every input, with the original layer profile and both unit heights. The decoder is still unnormalized. The same witness retains the integer multiplication law and the signed elementary commutator property.

### Normalize once on the entire product

[OrdersRebaseTripleScale](proofs/cyclic-orders/OrdersRebaseTripleScale.lean) controls the supremum plus the Lipschitz constant of the conjugated decoder. [OrdersRebaseTriplePairing](proofs/cyclic-orders/OrdersRebaseTriplePairing.lean) proves the correlation bound and the same shifted identities for this single normalization.

### Obtain a normalized fourth order witness for all low moduli

[OrdersRebaseJointWitness](proofs/cyclic-orders/OrdersRebaseJointWitness.lean) keeps the exact periods, both unit heights, the layer bounds and both metric estimates on one model. [OrdersRebaseJointEndpoint](proofs/cyclic-orders/OrdersRebaseJointEndpoint.lean) fixes the correlated scalar before the low modulus is chosen. Every low modulus admits a realization of that scalar and all the tapered shifts on its own joint product. The same witness retains the integer multiplication law and the signed elementary commutator property.

## Radix coordinates and cube averages

### Transport cube averages through a bijection on supported triples

[OrdersRadixDirections](proofs/cyclic-orders/OrdersRadixDirections.lean) sends the base and neighbors to new cube parameters. If either product is nonzero, the ternary identity on supported triples propagates to every vertex. [OrdersRadixTransport](proofs/cyclic-orders/OrdersRadixTransport.lean) proves equality of mixed averages for the repeated function and equality of its Gowers norms at every order.

### Pack two centered digits and one cyclic high coordinate

[OrdersRadixPeel](proofs/cyclic-orders/OrdersRadixPeel.lean) proves injectivity by two integer cancellations. [OrdersRadixEncoding](proofs/cyclic-orders/OrdersRadixEncoding.lean) gives the full bijection and the additive high shift. The two moduli can have common factors.

### Preserve all Gowers norms under centered digit packing

[OrdersRadixTernary](proofs/cyclic-orders/OrdersRadixTernary.lean) bounds the sum of three centered digits on the narrow support. [OrdersRadixPackedNorm](proofs/cyclic-orders/OrdersRadixPackedNorm.lean) applies the supported triple criterion and obtains equality of Gowers norms for functions supported on that box, at every order.

### Cancel the high phase at every order

[OrdersRadixHighFactor](proofs/cyclic-orders/OrdersRadixHighFactor.lean) bounds the Boolean degree of the product with one more affine input. [OrdersRadixHighPhase](proofs/cyclic-orders/OrdersRadixHighPhase.lean) computes the character product and proves cancellation when the degree is low enough.

### Average independently over the high cube parameters

[OrdersRadixHighMean](proofs/cyclic-orders/OrdersRadixHighMean.lean) proves the exact character average at fixed low vertices. [OrdersRadixSplit](proofs/cyclic-orders/OrdersRadixSplit.lean) separates the two cube parameter spaces without changing their shared vertex labels.

### Lower bound the Gowers norm of a supported character test

[OrdersRadixMarkedPhase](proofs/cyclic-orders/OrdersRadixMarkedPhase.lean) identifies the moment as the probability of a supported cube with trivial high phase. [OrdersRadixGridMoment](proofs/cyclic-orders/OrdersRadixGridMoment.lean) uses the Cartesian grid bound for partial separately Freiman maps on any positive number of factors. The frequency modulus need not be prime.

### Read the packed fourth order correlation at each low pair

[OrdersRadixPairTest](proofs/cyclic-orders/OrdersRadixPairTest.lean) supplies the fourth order norm bound on the original cyclic group. [OrdersRadixPairCoefficient](proofs/cyclic-orders/OrdersRadixPairCoefficient.lean) computes its pairing with an arbitrary signal and retains the same coefficient under every high translation.

### Retain a common coefficient for all high translations

[OrdersRadixResponseMass](proofs/cyclic-orders/OrdersRadixResponseMass.lean) counts the supported low pairs with a large coefficient. [OrdersRadixPairHit](proofs/cyclic-orders/OrdersRadixPairHit.lean) uses the profiled fourth order result at the packed modulus and gives the exact shift identity with the same signal and coefficient at every translation.

### Read every high sample with the correct least period

[OrdersRadixHighOrbit](proofs/cyclic-orders/OrdersRadixHighOrbit.lean) identifies the actual orbit representative after raising the main generator to the square of the low modulus. [OrdersRadixHighPeriod](proofs/cyclic-orders/OrdersRadixHighPeriod.lean) proves the three return conditions and exact decoder readings on the narrow support, with no coprimality condition.

### Measure separately Freiman frequencies by one periodic readout

[OrdersRadixMeasuredMode](proofs/cyclic-orders/OrdersRadixMeasuredMode.lean) restricts the joint model to the high and low variables with their own exact periods. [OrdersRadixMeasurePair](proofs/cyclic-orders/OrdersRadixMeasurePair.lean) retains a subset of the supplied narrow support where one large Fourier coefficient works for every high translation. It assumes the separately Freiman property on the actual support. The same witness retains the integer multiplication law and the signed elementary commutator property.

### Freeze one progression under an arbitrary distribution of sites

[OrdersRadixProbeLaw](proofs/cyclic-orders/OrdersRadixProbeLaw.lean) bounds the failure probability for complex tests using the existing variance estimate for a random affine progression. [OrdersRadixCommonProgression](proofs/cyclic-orders/OrdersRadixCommonProgression.lean) chooses one seed under any finite law on the occupied sites. The tests may share samples and depend on the site.

### Sample all retained pairs using one progression

[OrdersRadixSiteTest](proofs/cyclic-orders/OrdersRadixSiteTest.lean) retains the coefficient, the exact expectation at any shift and the lower bound on its magnitude. [OrdersRadixJointProbes](proofs/cyclic-orders/OrdersRadixJointProbes.lean) allows sites drawn from any finite joint law supported on the selected sets and uses one common seed in a prime high group.

### Compare two progressions from their phase labels and sampled values

[OrdersRadixProbePhase](proofs/cyclic-orders/OrdersRadixProbePhase.lean) bounds the variation of the modulating characters by the errors at the intercept and increment. [OrdersRadixProbeChange](proofs/cyclic-orders/OrdersRadixProbeChange.lean) transfers these bounds to the two limiting scores on the successful set.

### Recover the shifted character from two successful tests

[OrdersRadixProbeRatio](proofs/cyclic-orders/OrdersRadixProbeRatio.lean) removes the nuisance coefficient by comparing the zero shift and the requested shift. [OrdersRadixProbeAccuracy](proofs/cyclic-orders/OrdersRadixProbeAccuracy.lean) gives a sufficient tolerance linear in the coefficient lower bound, with no separate coefficient label.

### Reuse two phase labels for every requested shift

[OrdersRadixPhaseBins](proofs/cyclic-orders/OrdersRadixPhaseBins.lean) gives chord error at most two to the negative m from m plus three bits. [OrdersRadixPhasePair](proofs/cyclic-orders/OrdersRadixPhasePair.lean) labels the intercept and increment once and bounds the total number of labels independently of the number of shifts.

### Fix the progression length and the label cost

[OrdersRadixProbeBudget](proofs/cyclic-orders/OrdersRadixProbeBudget.lean) budgets a common progression for one percent failure. [OrdersRadixLabelBudget](proofs/cyclic-orders/OrdersRadixLabelBudget.lean) converts the error of two successful observations into a bound on the shifted characters, with explicit label counts.

### Compare all requested shifts on one event

[OrdersRadixBothShifts](proofs/cyclic-orders/OrdersRadixBothShifts.lean) keeps both observations for each request and all the coefficient lower bounds on one event of probability at least 99 percent. [OrdersRadixTestedCompare](proofs/cyclic-orders/OrdersRadixTestedCompare.lean) derives the requested chord accuracy for two successful sites with matching labels and close sampled values.

### Recover real differences from noisy powers of a phase

[OrdersRadixTurnChain](proofs/cyclic-orders/OrdersRadixTurnChain.lean) derives a quarter-turn bound at every step from the chord estimate at the preceding step. [OrdersRadixTurnError](proofs/cyclic-orders/OrdersRadixTurnError.lean) allows independent measurement errors at each scale without multiplying those errors by the final scale.

### Recover real coordinates on the common success event

[OrdersRadixDyadicTurns](proofs/cyclic-orders/OrdersRadixDyadicTurns.lean) computes the real error from the chord tolerance at every dyadic scale. [OrdersRadixRecoverMeasured](proofs/cyclic-orders/OrdersRadixRecoverMeasured.lean) compares two tested sites along any chain of calibrated requests with matching labels and close decoder samples. Calibration is an explicit hypothesis.

### Pack any finite list of real turns into one integer

[OrdersRadixTurnPacking](proofs/cyclic-orders/OrdersRadixTurnPacking.lean) inserts each request by a backwards rounding step. [OrdersRadixRoundPacking](proofs/cyclic-orders/OrdersRadixRoundPacking.lean) rounds the resulting real parameter at any sufficiently large modulus. The recovered turns have error at most the reciprocal of the radix.

### Preserve all additive relations while packing the targets

[OrdersRadixIntegralSum](proofs/cyclic-orders/OrdersRadixIntegralSum.lean) combines the errors in an integral basis with the exact row weights. [OrdersRadixPreserveRows](proofs/cyclic-orders/OrdersRadixPreserveRows.lean) chooses one modulus threshold for all rows and retains every four-term additive identity. There is no bound on this threshold in terms of support density.

### Calibrate all shifts against a single cyclic frequency per row

[OrdersRadixCharacterTurn](proofs/cyclic-orders/OrdersRadixCharacterTurn.lean) converts the turn estimate into a character estimate. [OrdersRadixCalibrate](proofs/cyclic-orders/OrdersRadixCalibrate.lean) preserves the vector table's additive identities and uses the same shifts for every row at all sufficiently large moduli. Later pullbacks retain the calibration.

### Select the frequency and shifts before restricting the pairs

[OrdersRadixCalibrationLines](proofs/cyclic-orders/OrdersRadixCalibrationLines.lean) preserves every true four-term line identity on each restriction. [OrdersRadixCalibratePair](proofs/cyclic-orders/OrdersRadixCalibratePair.lean) first fixes the uniform measurement budget and then chooses the frequency and shifts. Each subsequent dense restriction receives a witness on its own retained pairs.

### Place an arbitrary pair support inside the centered window

[OrdersRadixNarrowCells](proofs/cyclic-orders/OrdersRadixNarrowCells.lean) partitions two input clocks into 64 cells. [OrdersRadixNarrowSupport](proofs/cyclic-orders/OrdersRadixNarrowSupport.lean) chooses a common translation with at most six bits of density loss and also treats the pushforward of any finite probability law.

### Select actual measured pairs on any dense restriction

[OrdersRadixRestoreSites](proofs/cyclic-orders/OrdersRadixRestoreSites.lean) translates the line equations and returns each selected point to its original support. [OrdersRadixArbitraryPairs](proofs/cyclic-orders/OrdersRadixArbitraryPairs.lean) gives one prior choice of frequencies and shifts. The selection of the translated window and the orbit takes place after restriction.

### Restore the current triple completions of measured pairs

[OrdersRadixCompanions](proofs/cyclic-orders/OrdersRadixCompanions.lean) identifies the ordered low digits with the two companions of each triple coordinate. [OrdersRadixReturnTriples](proofs/cyclic-orders/OrdersRadixReturnTriples.lean) transfers a lower bound on the selected pairs to the actual triple set using their current completion density.

### Prepare measurements on each original projection

[OrdersRadixPrepared](proofs/cyclic-orders/OrdersRadixPrepared.lean) constructs a dense subset of the current triples and keeps the measured data on all later restrictions. [OrdersRadixPrepare](proofs/cyclic-orders/OrdersRadixPrepare.lean) chooses a single frequency and shift list for one projection before any dense restriction is specified.

### Retain the earlier hits under successive restrictions

[OrdersRadixMeasureCosts](proofs/cyclic-orders/OrdersRadixMeasureCosts.lean) fixes the density exponents for an arbitrary number of requests before the moduli. [OrdersRadixMeasureSequence](proofs/cyclic-orders/OrdersRadixMeasureSequence.lean) chooses a single dense set of triples with the measured data for each requested projection, recomputing the completion threshold at each stage.

### Use one high prime for every pair projection

[OrdersRadixPrepareMany](proofs/cyclic-orders/OrdersRadixPrepareMany.lean) fixes all the frequency tables and shift lists at the same modulus before selecting any restriction. [OrdersRadixCommonPrime](proofs/cyclic-orders/OrdersRadixCommonPrime.lean) chooses this prime above the sampling length and obtains one dense set of triples where all the requested projections are measured.

### Use all measured projections on the same experiment

[OrdersRadixMeasurements](proofs/cyclic-orders/OrdersRadixMeasurements.lean) collects one set of measured data per projection and reuses it for all that projection's requests. [OrdersRadixTestMeasurements](proofs/cyclic-orders/OrdersRadixTestMeasurements.lean) chooses one seed for a common event of mass at least 99 percent under any probability law supported on the final triples.

### Reuse the phase labels across each projection

[OrdersRadixProjectionLabels](proofs/cyclic-orders/OrdersRadixProjectionLabels.lean) gives the label count and identifies every character at the restored physical row. [OrdersRadixCompareReadings](proofs/cyclic-orders/OrdersRadixCompareReadings.lean) compares real values at two successful histories with matching projection labels and close observations along their measurement chain.

### Obtain one measured event for all the calibrated chains

[OrdersRadixExperiment](proofs/cyclic-orders/OrdersRadixExperiment.lean) fixes the high prime and measured data before specifying the law of the triples. [OrdersRadixSuccessfulEvent](proofs/cyclic-orders/OrdersRadixSuccessfulEvent.lean) retains mass at least 99 percent under that law and proves real recovery for any two successful sites with matching labels and close sampled values.

### Bound the cost of sampling and labeling all genuine rows

[OrdersRadixSamplePricing](proofs/cyclic-orders/OrdersRadixSamplePricing.lean) turns a quadratic bound on the total number of requests into explicit linear bit bounds for the progression length and decoder accuracy. [OrdersRadixNamePricing](proofs/cyclic-orders/OrdersRadixNamePricing.lean) includes the number of distinct names for fixed projection count in the same experiment.

### Allocate the scales using the height of each row

[OrdersRadixChainTable](proofs/cyclic-orders/OrdersRadixChainTable.lean) gives a separate range of scales to each real row and counts their sum. [OrdersRadixChainLaw](proofs/cyclic-orders/OrdersRadixChainLaw.lean) checks the required line identities on the actual projection and the exact calibration targets on each triple.

### Compare every real row at once

[OrdersRadixCompareRows](proofs/cyclic-orders/OrdersRadixCompareRows.lean) gives a real error bound for each row from the labels and samples on the common event. [OrdersRadixReadRows](proofs/cyclic-orders/OrdersRadixReadRows.lean) combines the sampling length, number of names and dense restriction for genuine separately Freiman tables whose total number of scales is quadratic in the bit parameter.

## Integral corrections and simultaneous measurements

### Keep integral polynomial corrections through conjugation

[OrdersArrayLiftIntegerFamilies](proofs/cyclic-orders/OrdersArrayLiftIntegerFamilies.lean) records integral ordinary coefficients and recovers integrality at all integer samples. [OrdersArrayLiftIntegerConjugate](proofs/cyclic-orders/OrdersArrayLiftIntegerConjugate.lean) preserves these coefficients through multiplication, inversion and conjugation of an integral constant.

### Choose the correcting translation with integral polynomial coefficients

[OrdersArrayLiftRoundLayer](proofs/cyclic-orders/OrdersArrayLiftRoundLayer.lean) records the ordinary integer coefficients at each rounded layer. [OrdersArrayLiftIntegerGauge](proofs/cyclic-orders/OrdersArrayLiftIntegerGauge.lean) combines the corrections with the integer group law, preserving the earlier half-unit bound on all residual coefficients.

### Put conjugated constants in the coefficient model

[OrdersArrayLiftTwistedFamily](proofs/cyclic-orders/OrdersArrayLiftTwistedFamily.lean) uses the filtered commutator to bound conjugation by a sample polynomial. [OrdersArrayLiftInCoordinates](proofs/cyclic-orders/OrdersArrayLiftInCoordinates.lean) recovers the polynomial at every real site and verifies integrality in the sorted model from the ordinary coefficients.

### Preserve every return time by polynomial conjugation

[OrdersArrayLiftConjugationMap](proofs/cyclic-orders/OrdersArrayLiftConjugationMap.lean) gives a multiplicative map into the coefficient model with the prescribed conjugate at every site. [OrdersArrayLiftConjugationReturn](proofs/cyclic-orders/OrdersArrayLiftConjugationReturn.lean) proves the lattice equivalence for all powers of any original element under the integer coefficient hypotheses.

### Recover the original translated readouts under conjugation

[OrdersArrayLiftRecoverLeft](proofs/cyclic-orders/OrdersArrayLiftRecoverLeft.lean) gives the precise right lattice factor and recovers every invariant readout. [OrdersArrayLiftConjugateMetric](proofs/cyclic-orders/OrdersArrayLiftConjugateMetric.lean) proves uniform bounds in both metrics on the entire coefficient model and on the image of the live group.

### Preserve integer multiplication and signed commutators under array formation

[OrdersArrayLiftCoeffForm](proofs/cyclic-orders/OrdersArrayLiftCoeffForm.lean) tracks each sample coefficient as an integer polynomial in the input coordinates, including through convolution. [OrdersArrayLiftModelLaw](proofs/cyclic-orders/OrdersArrayLiftModelLaw.lean) passes the resulting multiplication formula to the ordered model and proves that its elementary commutators are zero or single signed axes.

### Preserve live periods for all translated observations

[OrdersArrayLiftTransportLaw](proofs/cyclic-orders/OrdersArrayLiftTransportLaw.lean) gives the exact lattice, orbit and coset relations for the conjugated group map. [OrdersArrayLiftPeriodic](proofs/cyclic-orders/OrdersArrayLiftPeriodic.lean) combines them with the layer and metric bounds under the integer multiplication and signed axis assumptions. This result carries existing periods for left translations of a common live input. It does not assign a period to an arbitrary polynomial family.

### Carry the joint periods and the existing decoder together

[OrdersArrayLiftTripleTransport](proofs/cyclic-orders/OrdersArrayLiftTripleTransport.lean) transports the three commuting generators and detects their joint return exactly. [OrdersArrayLiftObservationDecoder](proofs/cyclic-orders/OrdersArrayLiftObservationDecoder.lean) composes the given decoder with the sample maps and recovers its values at every translated joint position.

### Represent shifts with affine numerical exponents

[OrdersArrayLiftSampleLine](proofs/cyclic-orders/OrdersArrayLiftSampleLine.lean) gives the ordinary sample grading for arbitrary affine combinations of the digits. [OrdersArrayLiftSamplePower](proofs/cyclic-orders/OrdersArrayLiftSamplePower.lean) applies exponential coordinates to obtain the right polynomial degree at every weight and agrees with the original group powers on integer differences.

### Handle negative shifts and repeated wraps of an orbit

[OrdersArrayLiftPowerReturn](proofs/cyclic-orders/OrdersArrayLiftPowerReturn.lean) proves integrality for signed integer multiples of the period. [OrdersArrayLiftShiftedOrbit](proofs/cyclic-orders/OrdersArrayLiftShiftedOrbit.lean) recovers the prescribed orbit at any translated index and retains a fixed invariant decoder after left multiplication.

### Collect signed integer shifts before reducing the three periods

[OrdersArrayLiftPowerCommute](proofs/cyclic-orders/OrdersArrayLiftPowerCommute.lean) proves the integer power and exchange identities for commuting elements. [OrdersArrayLiftIntegerWord](proofs/cyclic-orders/OrdersArrayLiftIntegerWord.lean) combines the three powers into one word and verifies its degree for affine numerical exponents.

### Recover all three shifted arguments at their original periods

[OrdersArrayLiftClockReduction](proofs/cyclic-orders/OrdersArrayLiftClockReduction.lean) collects the lattice factors on the right at every triple of integer exponents. [OrdersArrayLiftShiftVisit](proofs/cyclic-orders/OrdersArrayLiftShiftVisit.lean) gives the exact shifted decoder identity with a single left translation at every live position.

### Realize all affine placements with one set of commuting generators

[OrdersArrayLiftPlacement](proofs/cyclic-orders/OrdersArrayLiftPlacement.lean) records the numerical coordinates and their signed integer lifts at each requested site. [OrdersArrayLiftPlacedVisit](proofs/cyclic-orders/OrdersArrayLiftPlacedVisit.lean) supplies a single model and a decoder per site with exact periods, both unit heights, the full profile and a common Lipschitz bound.

### Encode a progression and its optional shifts on three clocks

[OrdersArrayLiftDigitLine](proofs/cyclic-orders/OrdersArrayLiftDigitLine.lean) lifts linear combinations of bounded digits in three cyclic coordinates with no restriction on the coefficients. [OrdersArrayLiftTrialList](proofs/cyclic-orders/OrdersArrayLiftTrialList.lean) uses one coordinate for the trial and one per optional offset, including a choice of no offset.

### Keep the layer exponents for longer progressions

[OrdersArrayLiftScaleProfile](proofs/cyclic-orders/OrdersArrayLiftScaleProfile.lean) absorbs a fixed multiple of the bit scale in each cumulative layer bound. [OrdersArrayLiftScaledVisit](proofs/cyclic-orders/OrdersArrayLiftScaledVisit.lean) gives one joint orbit with exact translated readings and a common exponential bound in both metrics.

### Read both samples of every measured shift on one orbit

[OrdersRadixPlaceMode](proofs/cyclic-orders/OrdersRadixPlaceMode.lean) uses the original normalized mode under three simultaneous affine shifts. [OrdersRadixTrialMode](proofs/cyclic-orders/OrdersRadixTrialMode.lean) includes both the unshifted reference and each high shift of the sampling progression in one orbit for any block of at most n requests.

### Compare shifted samples through a linear number of orbits

[OrdersRadixShiftBlocks](proofs/cyclic-orders/OrdersRadixShiftBlocks.lean) assigns up to U times n squared requests to U times n blocks, with n slots per block. [OrdersRadixBlockSamples](proofs/cyclic-orders/OrdersRadixBlockSamples.lean) proves that comparing the model points at high time zero controls every reference and every shifted sample on the given progression.

### Reduce every measured comparison to a uniform spatial tolerance

[OrdersRadixMeasurementBlocks](proofs/cyclic-orders/OrdersRadixMeasurementBlocks.lean) constructs blocks on the actual signals, low translations and calibrated offsets supplied by a valid measurement. [OrdersRadixBlocksClose](proofs/cyclic-orders/OrdersRadixBlocksClose.lean) derives the comparison at every request from a common distance bound at high time zero.

### Count all layers of the measured family

[OrdersRadixBlockCount](proofs/cyclic-orders/OrdersRadixBlockCount.lean) bounds the sum of the dimensions over the actual projection and block indices. [OrdersRadixBlockProfile](proofs/cyclic-orders/OrdersRadixBlockProfile.lean) bounds the cumulative layers by cubic, quadratic and linear functions of the scale and proves that all higher layers are empty.

### Recover rows at a common spatial tolerance

[OrdersRadixSpatialRows](proofs/cyclic-orders/OrdersRadixSpatialRows.lean) replaces all sample comparisons by model distances for the same successful progression. [OrdersRadixReadNear](proofs/cyclic-orders/OrdersRadixReadNear.lean) applies the reduction after the law has been specified, preserving the prime, measurement, probability bound and name count.

### Recover the exact low orbit on centered representatives

[OrdersRadixLowChart](proofs/cyclic-orders/OrdersRadixLowChart.lean) gives weighted polynomial coordinates for each measured block and preserves the observed value and the chain distance. [OrdersRadixLowKernel](proofs/cyclic-orders/OrdersRadixLowKernel.lean) proves that two low inputs represent the same right coset exactly when they are equal.

### Place every measured pair on the same centered triple

[OrdersRadixPairProjection](proofs/cyclic-orders/OrdersRadixPairProjection.lean) identifies the two complementary coordinates in their arithmetic order. [OrdersRadixPairGrade](proofs/cyclic-orders/OrdersRadixPairGrade.lean) gives the corresponding model coordinates for arbitrary graded inputs, including joint arrays, and recovers the original distance and exact congruence criterion on centered triples.

### Allow independent choices of representatives at the two measured positions

[OrdersRadixLowWrap](proofs/cyclic-orders/OrdersRadixLowWrap.lean) replaces centered clocks by congruent real lifts and preserves the actual decoder. [OrdersRadixPairWrap](proofs/cyclic-orders/OrdersRadixPairWrap.lean) transports both endpoints of the measured distance separately.

### Add physical triples using the actual left representative

[OrdersRadixAddClock](proofs/cyclic-orders/OrdersRadixAddClock.lean) collects the signed integer exponents before reducing the two clocks. [OrdersRadixAddPair](proofs/cyclic-orders/OrdersRadixAddPair.lean) transfers this law to measured projections and identifies the zero point.

### Project the measured models onto centered triples

[OrdersRadixPairFamily](proofs/cyclic-orders/OrdersRadixPairFamily.lean) describes the family without an auxiliary high prime. Each member has integer polynomial multiplication, signed commutators and a weighted polynomial on the same three real inputs. [OrdersRadixMeasuredFamily](proofs/cyclic-orders/OrdersRadixMeasuredFamily.lean) retains the original measured models and proves equality of the two distance tests.

### Recover all genuine rows using only geometry and a finite label

[OrdersRadixFamilyRows](proofs/cyclic-orders/OrdersRadixFamilyRows.lean) encodes the full progression label once per triple. [OrdersRadixReadFamily](proofs/cyclic-orders/OrdersRadixReadFamily.lean) selects the dense domain before the probability law and obtains simultaneous recovery on one event of probability at least 99 percent. The conclusion now uses only the original modulus.

### Observe the entire measured family along joint polynomial inputs

[OrdersRadixPairCurve](proofs/cyclic-orders/OrdersRadixPairCurve.lean) applies the coefficient construction separately to the original pair blocks, with common bounds in both metrics. [OrdersRadixFamilyCurve](proofs/cyclic-orders/OrdersRadixFamilyCurve.lean) counts the resulting layers and total dimension. These are integer curves before periodization.

### Compare measured rows on every integral sample

[OrdersRadixCurveNear](proofs/cyclic-orders/OrdersRadixCurveNear.lean) converts a common distance bound on the curves into a bound on the original pair models, allowing any congruent lifts. [OrdersRadixCurveRows](proofs/cyclic-orders/OrdersRadixCurveRows.lean) supplies the same curves for all sites of the integer sample box and recovers all rows at equal labels on the successful set.

### Use a single cyclic generator for all translated pairs

[OrdersRadixSlope](proofs/cyclic-orders/OrdersRadixSlope.lean) identifies the return times of the generator with the kernel of the projected homomorphism. [OrdersRadixLivePair](proofs/cyclic-orders/OrdersRadixLivePair.lean) establishes the period and relates the translated orbit to the original pair at any valid numerical lift.

### Preserve the projected kernel for every cyclic slope

[OrdersRadixPeriodicBlock](proofs/cyclic-orders/OrdersRadixPeriodicBlock.lean) fixes a transported model for an affine family of numerical translations. [OrdersRadixPeriodicSlope](proofs/cyclic-orders/OrdersRadixPeriodicSlope.lean) recovers the return condition for each cyclic slope and identifies every sampled coset at the actual translated pair.

### Transfer both distance bounds on every cyclic sample

[OrdersRadixPeriodicDistance](proofs/cyclic-orders/OrdersRadixPeriodicDistance.lean) compares the two translated positions in both metrics using a single family of periodic models. [OrdersRadixPeriodicFamily](proofs/cyclic-orders/OrdersRadixPeriodicFamily.lean) bounds the total dimension and the cumulative layers before choosing the slope.

### Recover measured rows on translated cyclic orbits

[OrdersRadixPeriodicNear](proofs/cyclic-orders/OrdersRadixPeriodicNear.lean) converts the orbit distance into the common spatial tolerance. [OrdersRadixPeriodicRows](proofs/cyclic-orders/OrdersRadixPeriodicRows.lean) proves recovery for all integral sample offsets and cyclic slopes with one family and gives its cumulative layer bounds and projected return criteria.

### Realize all translations given by bounded signed digits

[OrdersRadixOffsetLifts](proofs/cyclic-orders/OrdersRadixOffsetLifts.lean) lifts an arbitrary affine combination of physical directions to three real coordinates modulo integers. [OrdersRadixOffsetRows](proofs/cyclic-orders/OrdersRadixOffsetRows.lean) supplies one periodic family for all such offsets and cyclic slopes, retaining the successful set and the original labels.

### Count digits by the sum of the directional bit lengths

[OrdersRadixVariableWidth](proofs/cyclic-orders/OrdersRadixVariableWidth.lean) allocates digits separately to each direction and retains both signed endpoints. [OrdersRadixGroupDigits](proofs/cyclic-orders/OrdersRadixGroupDigits.lean) reassembles the same offsets in an arbitrary abelian group using one fixed list of directions whose length is linear in the scale.

### Measure long progressions and optional shifts together

[OrdersRadixWideRows](proofs/cyclic-orders/OrdersRadixWideRows.lean) applies the variable digit count to all physical triples. [OrdersRadixProgressionRows](proofs/cyclic-orders/OrdersRadixProgressionRows.lean) treats a long signed progression with a linear number of optional shifts and the unshifted reference on the same periodic family.

### Interleave an exact clock with any finite family of models

[OrdersRadixClockModel](proofs/cyclic-orders/OrdersRadixClockModel.lean) adjoins a circle at the common ambient step and keeps both unit heights. [OrdersRadixClockLaws](proofs/cyclic-orders/OrdersRadixClockLaws.lean) proves that the integer multiplication and signed axis rules persist, and that the extra coordinate contributes only at weight one.

### Give the product its exact period and recover each factor

[OrdersRadixClockGenerator](proofs/cyclic-orders/OrdersRadixClockGenerator.lean) combines all component generators with the original circle to certify the least positive return. [OrdersRadixClockProjection](proofs/cyclic-orders/OrdersRadixClockProjection.lean) reads each component on the product orbit and bounds its distance by the single product distance.

### Put the measured blocks and the clock on one ordered model

[OrdersRadixPackedWidth](proofs/cyclic-orders/OrdersRadixPackedWidth.lean) counts the coordinates of the product, including its single additional clock. [OrdersRadixPackedLaws](proofs/cyclic-orders/OrdersRadixPackedLaws.lean) proves realization, both unit heights, integer multiplication and the signed commutator rule for this model.

### Test all projected distances on one orbit of exact period

[OrdersRadixPackedOrbit](proofs/cyclic-orders/OrdersRadixPackedOrbit.lean) certifies the least positive return and each projected distance bound. [OrdersRadixPackedNear](proofs/cyclic-orders/OrdersRadixPackedNear.lean) recovers simultaneous comparison for the original rows from either metric on this orbit, with the original success and label hypotheses.

### Use one exact orbit for the full box of numerical translations

[OrdersRadixOrbitTest](proofs/cyclic-orders/OrdersRadixOrbitTest.lean) gives a common ordered model before the live period or direction is chosen. [OrdersRadixWideTest](proofs/cyclic-orders/OrdersRadixWideTest.lean) applies this to all translations with the stated total bit bound, using the same success condition and finite label for every comparison.

### Fix one successful set and label for all permitted offsets

[OrdersRadixProgressionTest](proofs/cyclic-orders/OrdersRadixProgressionTest.lean) covers both signed direction lists and long progressions with optional shifts. [OrdersRadixReadAll](proofs/cyclic-orders/OrdersRadixReadAll.lean) selects a dense domain first and gives each supported probability law one successful set and one finite label function. These choices hold for every subsequent offset list and slope.

### Recover the integer remainder of each measured row

[OrdersRadixRowInteger](proofs/cyclic-orders/OrdersRadixRowInteger.lean) counts the required signed digit positions and proves the integer comparison. [OrdersRadixRowSplit](proofs/cyclic-orders/OrdersRadixRowSplit.lean) applies this to a bounded lift with a correction fixed by the label and bounds the remainder by the original measurement depth.

### Reuse the measured positions for signed integer corrections

[OrdersRadixRowDigits](proofs/cyclic-orders/OrdersRadixRowDigits.lean) recovers each original real value with its signed digits and bounded lifts. [OrdersRadixRowAction](proofs/cyclic-orders/OrdersRadixRowAction.lean) gives the weighted identity and fixes every digit under one joint comparison, keeping the correction and sampling labels separate.

### Convert measured congruences to real row equations

[OrdersRadixRowCut](proofs/cyclic-orders/OrdersRadixRowCut.lean) separates the bounded lift, label correction and exact integer carry. [OrdersRadixRowCongruence](proofs/cyclic-orders/OrdersRadixRowCongruence.lean) constructs the split from a congruence on the actual successful set and proves digit agreement from a margin at just one endpoint.

### Bound the cost of moving a cut under any finite law

[OrdersRadixSeam](proofs/cyclic-orders/OrdersRadixSeam.lean) converts a missing margin into proximity to an integer of a prescribed residue. [OrdersRadixSeamCount](proofs/cyclic-orders/OrdersRadixSeamCount.lean) proves that at most one cut fails at any input and sums this bound under the original law.

### Clear all the row boundaries under the chosen law

[OrdersRadixCommonCut](proofs/cyclic-orders/OrdersRadixCommonCut.lean) bounds the probability that any row is too close to a cut by averaging over possible cuts. For at most U·n^k rows and n ≥ 1, [OrdersRadixClearEvent](proofs/cyclic-orders/OrdersRadixClearEvent.lean) gives a single cut with margin 2^(−(U+k+9)·n) on a subset of the starting event. Its probability is at least the starting probability minus 1/100.

### Recover exact integer digits from approximate turns

[OrdersRadixTurnClear](proofs/cyclic-orders/OrdersRadixTurnClear.lean) permits an independent integer correction on every row when comparing the two real lifts. [OrdersRadixClearRows](proofs/cyclic-orders/OrdersRadixClearRows.lean) gives one offset and a common margin on an event of probability at least 98 percent under the same law.

### Choose a common cut after the measured event

[OrdersRadixReliable](proofs/cyclic-orders/OrdersRadixReliable.lean) uses separate correction and measurement labels to compare integer digits. [OrdersRadixSelectRows](proofs/cyclic-orders/OrdersRadixSelectRows.lean) chooses a dense set before the law and retains one measured family, its label and one cut for the whole list of rows.

### Recover the same signed digits on all measured shifts

[OrdersRadixDigitOrbit](proofs/cyclic-orders/OrdersRadixDigitOrbit.lean) uses the orbit comparison and a bound on the remaining turns to prove equality of all the integer digits. [OrdersRadixDigitTests](proofs/cyclic-orders/OrdersRadixDigitTests.lean) uses those digits in the real row expansion and covers both general direction lists and long progressions with optional shifts.

### Separate the integer correction before applying real coefficients

[OrdersRadixRootLift](proofs/cyclic-orders/OrdersRadixRootLift.lean) preserves the integer congruence through all signed powers and omitted terms. [OrdersRadixRootScalar](proofs/cyclic-orders/OrdersRadixRootScalar.lean) gives the exact real output identity for an unrestricted linear functional, keeping the individual omitted terms separate.

### Bound the integer carry separately at each root coordinate

[OrdersRadixCutVector](proofs/cyclic-orders/OrdersRadixCutVector.lean) supplies the bounded lifts in the exact decomposition. [OrdersRadixCarrySize](proofs/cyclic-orders/OrdersRadixCarrySize.lean) bounds each carry by the corresponding original coordinate plus the cost of the digits and omissions, independently of the final linear functional.

### Preserve the cubic depth budget after lifting

[OrdersRadixCarryDepth](proofs/cyclic-orders/OrdersRadixCarryDepth.lean) charges a fixed number of extra places at each coordinate, including two units of clearance. [OrdersRadixCarryBudget](proofs/cyclic-orders/OrdersRadixCarryBudget.lean) gives the aggregate cubic bound for the same integer vector as the real output identity.

### Keep the omitted coordinate when multiplying a pair correction

[OrdersRadixTagProjection](proofs/cyclic-orders/OrdersRadixTagProjection.lean) reads the complementary singleton from a pair that omits one original input. [OrdersRadixTagExpansion](proofs/cyclic-orders/OrdersRadixTagExpansion.lean) regroups the real identity for any singleton multipliers into the bounded lifts, the common signed digits and three tagged pair functions.

### Use one digit list in the scalar output and the vector congruences

[OrdersRadixRowExpr](proofs/cyclic-orders/OrdersRadixRowExpr.lean) groups the original real expression into its main term, signed digit terms and three functions of a tag and a pair. [OrdersRadixVectorExpr](proofs/cyclic-orders/OrdersRadixVectorExpr.lean) makes the same substitution simultaneously in every defining coordinate and preserves the integral congruence.
