import OrdersAlignPrefix

/-! Collect the two ordinary axes of every measured table
without charging for its hidden width. -/
noncomputable section
namespace Cyclic.Orders.Joint.Align
open Finset
open NearFour (Vec Lifts StableGrid)
open NearFour.PairProof (join_lifts)
open NearFour.ShortGrid (Coeff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d k m n : ℕ} [NeZero p]
    {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {Z : ZMod p → Vec d}

omit [NeZero p] in
theorem rows {r' s' : ℕ}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {S : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → V}
    (hX : Lifts m X) (M : Menu.Plane p r' s' d n S f) :
    ∃ l, ∃ Z : ZMod p → Vec l, Lifts (m+n+n) Z ∧
      Includes Z X ∧ Includes Z M.Z ∧ Includes Z M.Y := by
  obtain ⟨_,W,hW,h₁,h₂⟩ := extend hX M.hz
  obtain ⟨_,U,hU,h₃,h₄⟩ := extend hW M.hy
  exact ⟨_,U,hU,h₃.trans h₁,h₃.trans h₂,h₄⟩

omit [NeZero p] in
lemma Includes.eval_zero {I : Type} [Fintype I] (h : Includes X Y)
    (x : I → ZMod p) (w : I → ℤ) (he : Menu.eval (X ∘ x) w = 0) :
    Menu.eval (Y ∘ x) w = 0 := by
  obtain ⟨g,hg⟩ := h
  funext i
  simpa only [Menu.eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,
    Function.comp_apply,hg] using congrFun he (g i)

omit [NeZero p] in
lemma Includes.inject {I : Type} [Fintype I] (h : Includes X Y)
    (x : I → ZMod p) (w : I → ℤ)
    (he : ∀ i, Menu.eval (X ∘ x) w i = 0) : Menu.eval (Y ∘ x) w = 0 :=
  h.eval_zero x w (funext he)

#print axioms rows
end Cyclic.Orders.Joint.Align
end
