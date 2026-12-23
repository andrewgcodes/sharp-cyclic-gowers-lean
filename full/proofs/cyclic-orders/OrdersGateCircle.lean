import OrdersGateMatch

/-! Recover a real response whenever the given circle
function has small representatives on the tested words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour.Metric (quotient quot_int residue_unique)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J k s n : ℕ} {A : I → Z m} {z : W → I} {o : I}

omit [Fintype I] in
lemma choose_real (f : I → UnitAddCircle) (hf : f o = 0) :
    ∃ g : I → ℝ, g o = 0 ∧ ∀ i, quotient (g i) = f i := by
  choose g hg using fun i => QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (1:ℝ)) (f i)
  refine ⟨Function.update g o 0,Function.update_self _ _ _,fun i => ?_⟩
  by_cases e : i = o
  · subst i;rw [Function.update_self,map_zero,hf]
  rw [Function.update_of_ne e]
  exact hg i

theorem circle_lift (h : Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    (f : I → UnitAddCircle) (hf : f o = 0)
    (ht : ∀ w, Tests A q w → ∃ b : ℝ, quotient b = eval f w ∧ |b| ≤ 1/16) :
    ∃ e : I → ℝ, e o = 0 ∧ (∀ i, |e i| ≤ eps s) ∧
      ∀ w, Tests A n w → ∀ b, quotient b = eval f w → |b| ≤ 1/16 → eval e w = b := by
  obtain ⟨g,hg,hf'⟩ := choose_real f hf
  have he (w : I → ℤ) : quotient (eval g w) = eval f w := by
    rw [← Menu.eval_map]
    simp only [hf']
  have hu : Flat (2^q) A g := by
    intro w hw hv
    obtain ⟨b,hb,hb'⟩ := ht w ⟨hw,hv⟩
    rw [center_eq ((he w).trans hb.symm) hb']
    exact hb'
  obtain ⟨_,e,he₀,he',_,h₁⟩ := match_errors h ho hk hq hs hg hu
  exact ⟨e,he₀,he',fun w hw b hb => h₁ w hw b ((he w).trans hb.symm)⟩

#print axioms circle_lift
end Cyclic.Orders.Joint.Test
end
