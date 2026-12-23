# One normalized witness of quadratic dimension

[§101 of the paper](https://github.com/andrewgcodes/cyclic-gowers-preprint/blob/fc733a18b44d595b549d77b50ec0f9aea26522a6/Gao-Cyclic-Gowers.pdf) · [Formal conclusion](proofs/cyclic-orders/OrdersExactFour.lean#L33-L42) · [Guide to the other statements](REVIEW.md)

The proof below traces the deduction from the linked Lean lemmas. It explains which estimates have to hold at the same scale. The constructions of the individual lemmas are in the source.

## The two budgets

Let $t\ge2$ be an integer and put $n=t^8$. Write $\epsilon(u)=2^{-u}$. For 1-bounded $f$ with $\|f\|_{U^4}\ge\epsilon(n)$ the goal is one normalized test with dimension $O(n^2)$ and correlation $\epsilon(O(n))$. Losing a factor $2^{O(n)}$ in correlation is affordable. Losing $2^{O(n^2)}$ would spoil the result, even if the dimension stayed within budget.

[Block](proofs/cyclic-orders/OrdersNearFourBlockDefs.lean#L15-L23) is a convenient intermediate conclusion. For every translated block in the eventual cyclic group it provides a linear orbit of the required period. The same orbit controls variation of the cutoff and, weighted by that cutoff, variation of the readout. For a block with parameters $(D,b)$, the dimension is at most $D$ and each of the two variations is bounded by $2^b$ times the orbit distance. For a 1-bounded factor the [cutoff product extends](proofs/cyclic-orders/OrdersNearFourTransfer.lean#L20-L44) with bound $2^{b+2}$. One can multiply two 1-bounded readouts by taking the product of their models. Dimensions add and the sum of two bounds $2^b$ is $2^{b+1}$.

| Quantity | Order | Where it is used |
|---|---|---|
| Active lifts and logarithmic losses | $t^8=n$ | Precision of the final test |
| Initial fractional coordinates | $t^9$ | Input to arithmetic refinement |
| Integer errors after refinement | $t^{10}$ | Extra characters in the frequency estimate |
| Directions for a common kernel | $t^{12}$ | Fourier box passed to the quadratic argument |
| Dimension of the final model | $t^{16}=n^2$ | Cubic and quadratic factors together |
| Auxiliary loss in the halving lemma | $t^{17}$ bits | Auxiliary tests and covers, separate from signal density |

## From a large fourth norm to a cubic factor

On a sufficiently large prime group, start with a real 1-bounded input and threshold $2^{-A n}$ for a fixed $A\ge1$. Constants below may depend on $A$. The prime can be chosen after $t$, but all constants in the bounds precede $t$.

**Separate the integer errors.** [Frequency selection](proofs/cyclic-orders/OrdersGowersExactFourExtract.lean#L29-L34) gives the label $q(a,x)=\xi(a,x).\mathrm{val}/p$ on a dense set of pairs. [Pairs 8](proofs/cyclic-orders/OrdersNearFourDefs.lean#L27-L57) uses that this label preserves additive quadruples in each variable separately. In real character lifts $Z,Y$ the representation has the form

$$
q(a,x)=P(Z(a),Y(x))+\sum_i U_i v_i(a,x),
\qquad v_i\equiv Q_i(Z(a),Y(x))\pmod 1,
$$

where $P,Q_i$ are bi-affine. There can be $O(t^9)$ terms. [Refine](proofs/cyclic-orders/OrdersDenomExactFourDefs.lean#L14-L35) reduces the number of such terms to $O(t^8)$ at the cost of an additional sum with $O(t^{10})$ bounded integer coordinates. Both steps allow restriction of the pair set, retaining density $2^{-O(n)}$. [Halving](proofs/cyclic-orders/OrdersPromoteExactFourDefs.lean#L24-L36) permits a log loss $O(t^{17})$ on an auxiliary set of tests, while the set of labels loses only $O(t^8)$ bits. [Uniformity for small scales](proofs/cyclic-orders/OrdersPromoteExactFour.lean#L22) is obtained by enlarging constants, which can be very large.

**Track Fourier mass.** [measured_packet](proofs/cyclic-orders/OrdersGowersExactFourMeasured.lean) combines these estimates. Read [Packet](proofs/cyclic-orders/OrdersGowersExactFourDefs.lean#L17-L41) as a statement about the squared Fourier mass of second derivatives on a positive fraction of pairs. A trilinear form $T$ acts on a test lift and two increments of $Z$. It is symmetric in its last two slots. The extra characters control the error in the modular approximation. At this stage one cannot just substitute the same lift into all three slots and integrate.

**Obtain local symmetry.** The [skew estimate](proofs/cyclic-orders/OrdersLowerExactFourDefs.lean#L14) bounds the distance to integers of multiples of $T(l,x,z)-T(x,l,z)$ on specified small sets. The denominator bound and density lower bound precede the requested accuracy. The denominator and retained subset may depend on it. [The chart construction](proofs/cyclic-orders/OrdersLayersExactFourAssembly.lean#L21) uses that order of choice. [Primitive](proofs/cyclic-orders/OrdersLayersExactFourGoal.lean#L13) outputs a single [kernel](proofs/cyclic-orders/OrdersFibreExactFourKernelDefs.lean#L14-L25) on $d=O(t^{12})$ directions and [four guarded cubic functions](proofs/cyclic-orders/OrdersLayersExactFourOutput.lean#L16-L31). On a set of triples of density $2^{-O(n)}$, their alternating product changes like each selected character for every good shift, up to error $1/10$. The character set depends on the pair. Each factor has the form $w(x)e(T'(u(x),u(x),u(x)))$ on $O(n)$ lifted coordinates. The [guard condition](proofs/cyclic-orders/OrdersControlExactFourDefs.lean#L10-L14) makes the weight small when the chosen lift jumps.

**Pass the residual signal to the next step.** [spectral_return](proofs/cyclic-orders/OrdersNetworkExactFourReturn.lean#L20-L33) takes one of these functions $g$ and a translate $a$. For $h(x)=f(x)\overline{g(a+x)}$ it gives

$$
\mathbb E_{i,j}\sum_{\xi\in P}
   |\widehat{\Delta_i\Delta_j h}(\xi)|^2 \ge 2^{-O(n)}.
$$

The band $P$ lies in the integer box generated by the same $d$ directions, with coefficients at most $2^{O(n)}$ in absolute value. The box bound alone gives only $|P|\le 2^{O(nd)}$. Choosing one frequency by dividing through by $|P|$ would not give the required estimate.

## Why the quadratic correction fits

**Keep the band.** [RelativeGraph](proofs/cyclic-orders/OrdersCoefficientsExactFourDefs.lean#L16-L31) selects many rows $a$ and a frequency $\xi(a)$ per row. The first derivative $\Delta_a h$ retains squared mass at least $2^{-O(n)}$ on $\xi(a)+P$. The sum and difference of the graph have [covers with vertical box errors](proofs/cyclic-orders/OrdersDropExactFourDefs.lean#L15-L22). [graphCoordinates](proofs/cyclic-orders/OrdersDropExactFour.lean#L24-L59) uses $O(n+d)$ coordinates. The proof uses [weak integer PFR](proofs/cyclic-orders/OrdersDropExactFourThin.lean#L82-L93) via [U3.Denom.weak](proofs/cyclic-u3/U3DenomWeak.lean#L14-L34).

**Correct the skew part.** The [row test](proofs/cyclic-orders/OrdersMomentsExactFourSkewDefs.lean#L34-L47) must work for every eligible localized positive-definite kernel. The frequency offset may depend on that kernel. This permits a later narrowing. Reciprocity and [Parseval for a masked kernel](proofs/cyclic-orders/OrdersMomentsExactFourPeak.lean) control the skew image. The [skew image bound](proofs/cyclic-orders/OrdersMomentsExactFourSkewStep.lean#L39-L50) is exponential in $O(n^3)$ because the Fourier support box has $O(n^2)$ coordinates at $O(n)$ bits each. This does not bound the carry coefficients. The proof does not allocate one direction per bit. [Saturation](proofs/cyclic-orders/OrdersMomentsExactFourSaturation.lean#L30-L83) selects a fibre, uses its polar and enforces vanishing on a smaller Bohr set. The [count](proofs/cyclic-orders/OrdersMomentsExactFourSaturationBudget.lean#L54-L70) fits the required information into $O(n^2)$ rows in radix $2^n$. The two carry expressions then agree exactly on that set.

**Integrate and multiply.** [Quadratic integration](proofs/cyclic-orders/OrdersPartnersExactFourIntegrate.lean#L30) works above a prime threshold of at least three so that dilation by two is invertible. [quadratic_of](proofs/cyclic-orders/OrdersApexExactFourRelative.lean#L22) applies it to the same $h$, since $d=O(t^{12})=O(n^2)$. The resulting bounded block $v$ has correlation $2^{-O(n)}$ with $h$. Consequently the single product $\overline{g(a+x)}v(x)$ has the desired product pairing with $f$. [guarded_blocks](proofs/cyclic-orders/OrdersLayersExactFourAssembly.lean#L61-L65) and [real_four](proofs/cyclic-orders/OrdersExactFourJoin.lean#L49-L77) give this product dimension $O(n^2)$ and logarithmic cost $O(n)$.

## Return to arbitrary moduli

[complex_rate and dyadic_rate](proofs/cyclic-orders/OrdersNearFourDyadic.lean) handle complex inputs and normalize the readout. [Transfer](proofs/cyclic-orders/OrdersPartnersTransferAll.lean#L17-L54) chooses an auxiliary prime at least the required threshold and $8N$ for $N\ge16$. For smaller $N$ a character suffices. The proof absorbs the cutoff and normalization losses in the correlation exponent.

Finally take the least $t$ such that $t^8$ reaches the dyadic bit count $b\ge2$ chosen at threshold $\delta$. Then $(t-1)^8<b$ and $t^8\le2^8 b$. The [choice of bit count](proofs/cyclic-u4/ControlPeriodTransfer.lean#L16-L19) ensures $2^{-t^8}\le 2^{-b}\le\delta/1024$. Since $b\le 12\log_2(2/\delta)$, [the change of scale](proofs/cyclic-orders/OrdersUnitsExactFourParameter.lean#L14-L79) gives $t^{16}=O(\log_2^2(2/\delta))$ and $2^{-O(t^8)}\ge(\delta/2)^C$ with an absolute $C$. The [final statement](proofs/cyclic-orders/OrdersExactFour.lean#L33-L42) puts both estimates on the same normalized readout.
