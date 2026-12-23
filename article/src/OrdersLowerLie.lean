import OrdersLowerLieFinite
import OrdersLowerSegments
import OrdersLower

/-! Matching lower bounds under arbitrary fixed rationality of the
Lie basis. The same coefficient in the dimension estimate works for
all competitor steps and both quotient metrics on intervals. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem segment_lower_lie (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, ∀ G : Model d, G.step ≤ k → G.Rationality M →
          ∀ g : ℤ → Vec d, G.Curve g →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → (LipschitzWith L F ∨ G.WordLipschitz L F) →
          η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ →
            scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ) := by
  obtain ⟨D,f,hd,hf,hn,hc⟩ := segment_threshold s hs hδ hu
  refine ⟨f,hf,hn,?_⟩
  intro k M L η he
  obtain ⟨B,hB⟩ := presentation_bound D k M
  obtain ⟨P,hP⟩ := hc.uniform k B L (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp ht d G hs' hG g hg F hF hl hm
  apply hd.trans
  apply Nat.cast_le.mpr
  by_contra! hd'
  exact (not_lt_of_ge (hm.trans (hP p hp ht d hd' G hs' (hB hd' G hs' hG) g hg F hF hl))) (half_lt_self he)

theorem polynomial_lower_lie (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, ∀ G : Model d, G.step ≤ k → G.Rationality M →
          ∀ g : ZMod p → Vec d, G.Polynomial g →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
          η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ →
            scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ) := by
  obtain ⟨D,f,_,hd,hf,hn,hc⟩ := threshold_family s hs hδ hu
  refine ⟨f,hf,hn,?_⟩
  intro k M L η he
  obtain ⟨B,hB⟩ := presentation_bound D k M
  obtain ⟨P,hP⟩ := hc.uniform k B L (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp ht d G hs' hG g hg F hF hl hm
  apply hd.trans
  apply Nat.cast_le.mpr
  by_contra! hd'
  exact (not_lt_of_ge (hm.trans (hP p hp ht d hd' G hs' (hB hd' G hs' hG) g hg F hF hl))) (half_lt_self he)

#print axioms segment_lower_lie
#print axioms polynomial_lower_lie
end Cyclic.Orders.Nil.Lower
end
