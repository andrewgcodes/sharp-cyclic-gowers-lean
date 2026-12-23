import OrdersPromoteNearFour

/-! Matching at small geometric distances is sufficient. At larger
distances the absolute bound on each update applies. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open scoped Classical
set_option autoImplicit false
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Nonempty S]
  {m : ℕ} {η R L δ ε : ℝ} {g g' : S → ℝ}

theorem sensitivity_ge_two (m : ℕ) (hη : 0 < η) (hu : η ≤ 1) :
    2 ≤ sensitivity m η := by
  rw [sensitivity,le_div_iff₀ hη]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem update_stable_of_local {y : I → ℝ} {y' : J → ℝ}
    {φ : I → S → ℂ} {φ' : J → S → ℂ} {out : I → ℂ} {out' : J → ℂ}
    (hi : Fintype.card I ≤ 2^m) (hη : 0 < η) (hu : η ≤ 1) (hR : 1 ≤ R)
    (hL : 1 ≤ L) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hm : δ ≤ L⁻¹ → Matching R (L*δ) y y' φ φ' out out')
    (hg : ∀ l, |g l| ≤ 1) (hf' : ∀ i l, ‖φ' i l‖ ≤ 1)
    (ho : ∀ i, ‖out i‖ ≤ 1) (ho' : ∀ i, ‖out' i‖ ≤ 1)
    (hc : ∀ l, |g l - g' l| ≤ ε) :
    |update m η R y g φ out - update m η R y' g' φ' out'| ≤
      sensitivity m η * L * (δ+ε) := by
  have hl := zero_lt_one.trans_le hL
  have hs := sensitivity_ge_two m hη hu
  rw [mul_assoc]
  rcases le_total δ L⁻¹ with h|h
  · refine (update_stable hi hη hu hR (mul_nonneg hl.le hd) he (hm h) hg hf' ho ho' hc).trans ?_
    rw [mul_add L]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_left he hL))
      (by linarith only [hs] : 0 ≤ sensitivity m η)
  have h₁ : 1 ≤ L * (δ+ε) := by
    rw [← mul_inv_cancel₀ hl.ne']
    exact mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right he)) hl.le
  exact (abs_sub _ _).trans ((add_le_add (update_bound m η R y g φ ho)
    (update_bound m η R y' g' φ' ho')).trans
      ((by linarith : 1 + 1 ≤ sensitivity m η).trans (le_mul_of_one_le_right (by linarith) h₁)))

#check update_stable_of_local
#print axioms update_stable_of_local
end Cyclic.Orders.NearFour.Selector
end
