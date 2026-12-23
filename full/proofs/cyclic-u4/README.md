# Lean proofs for the cyclic U⁴ manuscript

[Paper, §§48–65](https://github.com/andrewgcodes/cyclic-gowers-preprint/blob/fc733a18b44d595b549d77b50ec0f9aea26522a6/Gao-Cyclic-Gowers.pdf) · [Module list](modules.txt)

Section numbers here refer to the standalone manuscript. Theorem 1.1 is Theorem 48.1 in the combined paper, Theorem 8.4 is Theorem 55.4, and Corollary 8.6 is Corollary 55.6. For the normalized square bound in §101 see [OrdersExactFour](../cyclic-orders/OrdersExactFour.lean#L33).

## Main results

[Theorem 1.1](Theorem11.lean) is `Cyclic.theorem_1_1`. One positive integer C works for every positive cyclic order N, every real δ in (0, 1] and every complex function bounded by one with U⁴ norm at least δ. The correlation is at least $(\delta/2)^C$, and the dimension is at most $C(\log_2(2/\delta))^C$. The same function on the compact Lie quotient has supremum bound A and Lipschitz bound L with A + L ≤ 1 for both metrics.

[`Cyclic.fourth_power`](Theorem11.lean) expands the sixteenth power of the norm into the derivative recursion. [`Cyclic.inverse`](CyclicInverse.lean) gives the ordered coordinates. [`Model.Realized`](CoordRealize.lean) records the Lie group, proper filtration, lattice, compactness, adapted basis and both height bounds of two. The orbit is linear with its Nth power in the lattice. [The chain metric](CoordChain.lean) uses left displacements in either orientation. [The word metric](CoordRealize.lean) takes the infimum of the costs of generator words.

[Theorem 8.4](Theorem84.lean) is `Cyclic.theorem_8_4`. The output rank is at most $d+C(\log_2(2K))^2$. The side bound depends on the alphabet size, the initial box and K. The retained fraction is at least $K^{-C}$. The lower bound `Cyclic.theorem_8_4_sharp` gives prime cyclic examples with integer labels for arbitrarily large K, for every fixed agreement and side exponent. It uses the integer base-two logarithm and two blocks of digits.

The functions on partial domains are extended to the whole group and paired with a predicate for the original domain. Cardinalities in `Counting.size`, `Counting.num` and `Cube.len` are real numbers. Entropy calculations use natural logarithms. The final statements use base two.

## Further consequences

[The side-length obstruction](DescentSide.lean) is `Cyclic.DescentSide.sharp_log`. The same integer labels on prime cyclic groups force both the rank obstruction and a lower bound on rank times logarithmic side. The proof counts sums of products of two blocks of digits by fixing linearly independent left inputs and varying the right inputs. The bound uses the actual number of distinct labels.

[The normalized interval corollary](IntervalU4.lean) is `Cyclic.interval_U4`. The function on [0,N) is extended by zero to the cyclic group of order 8N. Division by the norm of the interval indicator gives the normalized norm. The test on the interval retains the ambient period 8N.

[Corollary 8.6](UniversalCubes.lean) is `Cyclic.corollary_universal`. A single list of integer-valued coordinates on a single retained set works for all rational readouts respecting the colours and cube identities. The proof applies Theorem 8.4 to the vector of simultaneous evaluations.

## Proof map

| Manuscript | Lean entry points |
|---|---|
| §§2–6 | [Coordinates](Coord.lean), [lifts](CoordLift.lean), [intersection and compression](CubicTools.lean), [cube hierarchy](CubeHierarchy.lean) |
| §§7–8 | [Individual coordinates](ShortIndividual.lean), [common inputs](NetworkCommon.lean), [common rows](Partners.lean), [common denominators](Denom.lean), [finite cubes](FiniteCubes.lean) |
| §8.4 | [Mixed rank reduction](LinkRankMixed.lean), [radial position](ControlRadial.lean), [direct sums](GowersRank.lean), [sharp rows](PartnersRank.lean), [upper bound](DenomRankLog.lean), [sharpness](DescentSharp.lean) |
| §§9–12 | [Character lifts](ShortLift.lean), [dilation](NetworkDilation.lean), [strip](PartnersStripBounds.lean), [return](DenomReturn.lean), [descent](Descent.lean), [quadratic agreement](LinkQuadratic.lean) |
| §§13–15 | [Frequency extraction](GowersExtraction.lean), [fibres](CoordFibre.lean), [sampling](Sampling.lean), [gluing](GowersGlue.lean), [array realization](ShortSample.lean), [diagonal products](LinkDiagonal.lean), [prime theorem](GowersPrime.lean) |
| §§16–18 | [Coordinate bounds](Control.lean), [suspension](ControlPeriod.lean), [dyadic resolution](CoordResolutionCor.lean), [finite transfer](GowersTransfer.lean), [cyclic conclusion](ControlPeriodTransfer.lean) |

The unconditional finite-group results `Cyclic.integral_cubes` and `Cyclic.cubes_with_box_error` use [`Partners.rows`](Partners.lean). The formal proof uses rational propagation where the paper proves a stronger integral statement, a finite padding argument for transfer and a compactness argument with linear maps for radial position. The formalization covers the statements above.

## Verification

Use the [replay instructions](../../README.md) from the supplement root. The [selection](nanoda.json) lists the declarations for the independent check. The [original instructions](../../verification/readmes/cyclic-u4.txt) are preserved for comparison with the historical source hashes.
