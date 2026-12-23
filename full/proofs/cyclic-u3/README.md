# Logarithmic dimension in the cyclic U³ inverse theorem

The standalone sections 1–8 correspond to [§§40–47 of the combined paper](https://github.com/andrewgcodes/cyclic-gowers-preprint/blob/fc733a18b44d595b549d77b50ec0f9aea26522a6/Gao-Cyclic-Gowers.pdf).

[Theorem 1.1 (now 40.1)](U3Theorem11.lean) is `Cyclic.U3.theorem_1_1`. A single positive integer $C$ works for all positive orders $N$, all $0<\delta\leq1$ and all complex functions bounded by one with $U^3$ norm at least $\delta$. It gives at most $C\log_2(2/\delta)$ factors of the standard three-dimensional Heisenberg nilmanifold, with correlation at least $(\delta/2)^C$.

Each factor has [multiplication](U3CoordDefs.lean) $(s,t,z)(s',t',z')=(s+s',t+t',z+z'+ts')$. The [right quotient](U3CoordQuotient.lean) uses the integer lattice. The generator in every factor has its $N$th power in the lattice. This makes $N$ a period and allows a smaller least period. The dimension is three times the number of factors. The supremum bound and Lipschitz constant of the single readout sum to at most one. The statement uses the simultaneous chain metric. The proof of `H.chain_formula` identifies its step costs with the minimum of the two oriented sup norms.

[`Cyclic.U3.eighth_power`](U3Theorem11.lean) expands the norm using multiplicative differences. [`Cyclic.U3.interval`](U3Theorem11.lean) has the same conclusion with the normalized interval norm. Its input uses zero extension to the group of order $8N$ and the output has period $N$.

This supplement proves the upper bound and interval corollary. The manuscript's separate dimension lower bound is outside its scope. The proofs use classical choice to establish existence.

## Proof map

| Step | Lean entry points |
|---|---|
| Extract large partial Fourier coefficients and a graph of small doubling | [Graph](U3GowersGraph.lean), [energy](U3GowersEnergy.lean), [Balog–Szemerédi–Gowers](U3GowersBSG.lean) |
| Find a common spectrum and lift the selected points to an integer lattice | [Entropy and spectrum](U3Network.lean), [arc estimate](U3LinkArc.lean), [lifts](U3LinkLattice.lean), [count](U3LinkCount.lean), [weak PFR](U3DenomWeak.lean) |
| Obtain logarithmically many coordinates | [Lattice widths](U3Short.lean), [two coordinate systems](U3ShortCoordinates.lean), [digit splitting](U3Denom.lean), [assembly](U3LinkCoordinates.lean) |
| Predict integer labels and combine guesses on a common orbit | [Prediction](U3Partners.lean), [Heisenberg realization](U3Descent.lean), [averaging squares](U3GowersAverage.lean) |
| Restrict to lines and obtain a single periodic sequence | [Prime bound](U3Gowers.lean), [change of period](U3ControlPeriod.lean), [cyclic transfer](U3Control.lean), [interval](U3ControlInterval.lean) |

Several proof choices differ from the manuscript. Both coordinate problems take place on a finite plane. Lifting two short ordinary coordinates and the selected Fourier phases avoids an infinite dual. Projecting along a shortest integral vector gives a lattice basis with the required total logarithmic width. A normalized tent and its autocorrelation on the finite group give the prediction kernel. Polarization builds the readout directly on standard three-dimensional factors.

## Verification

Use the [replay instructions](../../README.md) from the supplement root. The [selection](nanoda.json) lists the declarations for the independent check. The [original instructions](../../verification/readmes/cyclic-u3.txt) are preserved for comparison with the historical source hashes.
