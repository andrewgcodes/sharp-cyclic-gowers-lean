import OrdersUnitsExactFourScale
import OrdersAll

/-! With normalization the lower bound for unrestricted Lipschitz
constants continues to apply. We compare real exponents and keep
the lower and upper claims on the same class of normalized tests. -/
noncomputable section
namespace Cyclic.Orders
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

def NormalizedFourth (e : ℝ) : Prop :=
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^e ∧
        ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

theorem NormalizedFourth.relax {e : ℝ} (h : NormalizedFourth e) :
    Goal.Attainable 4 e := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,by exact_mod_cast hC,fun δ hδ _ =>
    ⟨1,(δ/2)^C,le_rfl,by positivity,?_⟩⟩
  intro N _ f hf hu
  obtain ⟨d,hd,G,hk,hG,_,_,a,ha,_,F,L,hl,hw,hb,hρ⟩ := H N δ hδ f hf hu
  have hL : (L:ℝ) ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg (F (G.project 0)))).trans (hb _)
  exact ⟨d,hd,G,hk,hG,a,ha,F,L,hL,fun x =>
    (le_add_of_nonneg_right L.coe_nonneg).trans (hb x),hl,hw,hρ⟩

theorem NormalizedFourth.least (h : NormalizedFourth 2) :
    IsLeast {e : ℝ | NormalizedFourth e} 2 := by
  refine ⟨h,fun e he => ?_⟩
  have hl := (minimum_exponent 4 (by decide)).2 (show Goal.Attainable 4 e from
    NormalizedFourth.relax he)
  norm_num at hl
  exact hl

#print axioms NormalizedFourth.relax
#print axioms NormalizedFourth.least
end Cyclic.Orders
end
