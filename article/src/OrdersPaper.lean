import OrdersAll
import OrdersPaperBounds

/-! The two inverse estimates with the commutator x⁻¹ y⁻¹ x y,
and a correlation written as the mean of a product. -/
noncomputable section
namespace Cyclic.Orders
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem normalized_paper (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,hC,H⟩ := normalized s hs
  refine ⟨C,hC,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hm,F,L,hl,_,hb,hc⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hstep,hG,G.paper_presentation hG,a,ha,hm,fun x => conj (F x),L,
    G.conjugate hl,fun x => by rw [Complex.norm_conj]; exact hb x,hc⟩

theorem optimal_paper (s : ℕ) (hs : 2 ≤ s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧
          (∀ x, ‖F x‖ ≤ 1) ∧ G.PaperLipschitz L F ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,B,hC,hB,H⟩ := optimal s hs
  refine ⟨C,B,hC,hB,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hm,F,L,hL,hb,hl,_,hc⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hstep,hG,G.paper_presentation hG,a,ha,hm,fun x => conj (F x),L,hL,
    fun x => by rw [Complex.norm_conj]; exact hb x,G.conjugate hl,hc⟩

#print axioms normalized_paper
#print axioms optimal_paper
end Cyclic.Orders
end
