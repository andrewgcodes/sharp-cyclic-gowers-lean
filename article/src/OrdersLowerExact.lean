import OrdersLowerLie

/-! A single unit-modulus witness for each pair (m,r). All fixed
competitor steps, both rationality and metric conventions, and both
periodic morphisms and unrestricted segments are tested on this witness.
The dimension here is the exact dimension of the shift model. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem exact_family (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^(m*r) ≤ Gowers.U (m+2) (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, d < m*r + (r+1)^m → ∀ G : Model d, G.step ≤ k →
          (G.Rationality M ∨ G.PresentationHeight M) →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → (LipschitzWith L F ∨ G.WordLipschitz L F) →
          (∀ g : ℤ → Vec d, G.Curve g →
            ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ ≤ ε) ∧
          (∀ g : ZMod p → Vec d, G.Polynomial g →
            ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ ≤ ε) := by
  obtain ⟨f,hf,hn,hc⟩ := segment_family m r hm hr
  refine ⟨f,hf,hn,?_⟩
  intro k M L ε he
  obtain ⟨B,hB⟩ := presentation_bound (dim m r) k M
  obtain ⟨P,hP⟩ := hc.uniform k (max B M) L he
  refine ⟨P,?_⟩
  intro p _ hp ht d hd G hs hG F hF hl
  have hH : G.PresentationHeight (max B M) := by
    intro i j t
    rcases hG with h|h
    · exact (hB hd G hs h i j t).trans (Nat.cast_le.mpr (le_max_left _ _))
    exact (h i j t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hcurve (g : ℤ → Vec d) (hg : G.Curve g) :=
    hP p hp ht d hd G hs hH g hg F hF hl
  refine ⟨hcurve,?_⟩
  intro g hg
  obtain ⟨a,ha,heq⟩ := hg.lift_zmod
  have hi (x : ZMod p) : G.project (a x.val) = G.project (g x) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using G.project_eq.mpr (heq x.val)
  simpa only [hi] using hcurve a ha

#print axioms exact_family
end Cyclic.Orders.Nil.Lower
end
