import OrdersNearFourDefs

/-! A correspondence is required only where at least one taper may
contribute. The same correspondence is used for every sample and
the value at the output clock. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open scoped Classical
set_option autoImplicit false

def Matching {I J S : Type} (R δ : ℝ) (y : I → ℝ) (y' : J → ℝ)
    (φ : I → S → ℂ) (φ' : J → S → ℂ) (out : I → ℂ) (out' : J → ℂ) : Prop :=
  ∃ (s : Finset I) (t : Finset J) (e : s ≃ t),
    (∀ i, i ∉ s → 2*R ≤ y i) ∧ (∀ i, i ∉ t → 2*R ≤ y' i) ∧
    ∀ i : s, |y i - y' (e i)| ≤ δ ∧
      (∀ l, ‖φ i l - φ' (e i) l‖ ≤ δ) ∧ ‖out i - out' (e i)‖ ≤ δ

def sensitivity (m : ℕ) (η : ℝ) : ℝ := 10^7 * ((m:ℝ)+2)^2 / η

lemma Matching.mono {I J S : Type} {R δ ε : ℝ} {y : I → ℝ} {y' : J → ℝ}
    {φ : I → S → ℂ} {φ' : J → S → ℂ} {out : I → ℂ} {out' : J → ℂ}
    (h : Matching R δ y y' φ φ' out out') (he : δ ≤ ε) :
    Matching R ε y y' φ φ' out out' := by
  obtain ⟨s,t,e,hs,ht,h⟩ := h
  exact ⟨s,t,e,hs,ht,fun i => ⟨(h i).1.trans he,fun l => ((h i).2.1 l).trans he,
    (h i).2.2.trans he⟩⟩

#print axioms Matching.mono
end Cyclic.Orders.NearFour.Selector
end
