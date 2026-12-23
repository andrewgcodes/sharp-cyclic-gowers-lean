import LinkRankMixed
import CoordRankPFR
import ControlRadial
import PartnersRank
import DenomRankLog
import DescentSharp

/-!
# Theorem 8.4 on finite abelian groups

The original error list is paid for once. The additional rank depends
only on the cube density. The bit cost also depends on the alphabet size
and the original box. The lower bound uses prime order and integer labels.
-/
noncomputable section
namespace Cyclic
open Counting Cube
set_option autoImplicit false

theorem sharp_mixed : Partners.Rank.Mixed := RankGraph.mixed Coord.Rank.weakPFR

theorem sharp_rows : Partners.Rank.RowsRank :=
  Partners.Rank.rows_rank sharp_mixed (@Control.radial)

/-- Upper bound with real alphabet, density and side parameters. -/
theorem theorem_8_4 :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (d : ℕ) (K M B : ℝ) (P : Fin d → V),
      2 ≤ K → 1 ≤ M → 1 ≤ B → (Cyclic.symbols A q : ℝ) ≤ M →
      size H^4/K ≤ num (fun u : Box H => internal A u ∧
        ∃ z : Fin d → ℤ, (∀ j, |(z j:ℝ)| ≤ B) ∧ delta q u = ∑ j, z j • P j) →
      ∃ r : ℕ, (r:ℝ) ≤ d+C*(Real.logb 2 (2*K))^2 ∧
        ∃ (W : Fin r → V) (S : Finset H), size H/K^C ≤ len S ∧
          ∀ x ∈ S, A x ∧ ∃ z : Fin r → ℤ,
            (∀ j, |(z j:ℝ)| ≤ (2:ℝ)^((2+d+Real.logb 2 (2*B*M*K))^C)) ∧
              q x = ∑ j, z j • W j :=
  Denom.Rank.box_error_log sharp_mixed (Partners.Rank.individual sharp_mixed) sharp_rows

/-- Every fixed agreement and bit exponent requires quadratic logarithmic
rank on examples with unbounded K, even for a zero-dimensional error box. -/
theorem theorem_8_4_sharp (L S R : ℕ) :
    ∃ K : ℕ, R < K ∧ 2 ≤ K ∧
    ∃ (p : ℕ) (hp : Nat.Prime p), letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ (A : ZMod p → Prop) (q : ZMod p → ℤ),
        (∀ t, internal A t → delta q t = 0) ∧
        size (ZMod p)^4/(K:ℝ) ≤ cubeCount A (fun x => (q x : ℚ)) ∧
        ∀ (d : ℕ) (P : Fin d → ℚ) (T : Finset (ZMod p)),
          size (ZMod p)/(K:ℝ)^L ≤ len T →
          (∀ x ∈ T, A x ∧ Denom.Exact.IBox (DescentSharp.sideBits (Cyclic.symbols A q) K S)
            P (q x : ℚ)) →
          (Nat.log 2 (2*K))^2 ≤ 625*d :=
  DescentSharp.sharp_log L S R

#print axioms sharp_mixed
#print axioms sharp_rows
#print axioms theorem_8_4
#print axioms theorem_8_4_sharp
end Cyclic
