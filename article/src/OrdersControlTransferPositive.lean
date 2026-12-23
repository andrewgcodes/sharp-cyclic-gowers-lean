import OrdersControlTransfer
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
open scoped NNReal BigOperators ComplexConjugate

/-- The upper bound with arbitrary positive threshold. A unit-bounded input satisfying the
uniformity hypothesis automatically forces this threshold to be at most one. -/
theorem upper_of_finite_pos {s : ℕ} (hs : 2 ≤ s) (he : Transfer.UnitEmbed)
    (h : Transfer.FinitePrime s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧
          ∃ G : Model d, G.step = s-1 ∧ G.Realized ∧ ∃ a : G.Point, a^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
              LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨C,B,hC,hB,hN⟩ := upper_of_finite hs he h
  refine ⟨C,B,hC,hB,?_⟩
  intro N _ δ hδ f hf hu
  exact hN N δ hδ (hu.trans (Gowers.U_one_bound s hf)) f hf hu

#print axioms upper_of_finite_pos
end Cyclic.Orders.Nil
