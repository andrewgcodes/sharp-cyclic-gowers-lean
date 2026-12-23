import SharpObstructionDimension
import SharpPeriodicLower

/-!
# Optimal dimension for the cyclic fourth Gowers norm

A budget has to work on every nonzero period. In the necessity
direction the other parameters can be arbitrarily poor functions of
the threshold. They only have to be fixed before choosing the period.
-/
noncomputable section
namespace Cyclic.Sharp
open Coord
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

def Budget (δ D B η : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
    ∃ d : ℕ, (d:ℝ) ≤ D ∧ ∃ G : Model d, G.Realized ∧
      ∃ g : G.Point, g^N ∈ G.lattice ∧ ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B ∧
        (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
        η ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖

theorem optimal_dimension :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
        Budget δ (C*Real.logb 2 (2/δ)^2) (B δ) ((δ/2)^C) ∧
        ∀ D L η : ℝ, 0 < η → Budget δ D L η → Real.logb 2 (2/δ)^2 / 8 ≤ D := by
  obtain ⟨C,B,hC,hB,H⟩ := cyclic_four
  refine ⟨C,B,hC,hB,?_⟩
  intro δ hδ hu
  refine ⟨fun n _ => H n δ hδ (by linarith),?_⟩
  intro D L η he hb
  refine (div_le_iff₀' (by norm_num : (0:ℝ) < 8)).mpr ?_
  apply necessary_dimension hδ hu he 2 L.toNNReal
  intro p _ _ f hf h
  obtain ⟨d,hd,G,hG,g,hg,F,A,ha,hf',hl,_,hc⟩ := hb p f (fun x => (hf x).le) h
  refine ⟨d,hd,G,(G.presentation_iff _).mpr hG.group_height,g,hg,F,hf',?_,hc⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  exact (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
    (ha.trans (Real.le_coe_toNNReal _)) dist_nonneg)

#print axioms cyclic_four
#print axioms periodic_lower
#print axioms optimal_dimension
end Cyclic.Sharp
end
