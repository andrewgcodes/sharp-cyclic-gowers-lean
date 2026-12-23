import OrdersApexOptimal

/-! Comparison of a power-law dimension obstruction with a candidate
real exponent at arbitrary small thresholds. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Filter
set_option autoImplicit false
variable {s : ℕ}

theorem exponent_of_growth {c A e : ℝ} (hc : 0 < c)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 →
      c*Real.logb 2 (2/δ)^(s-2) ≤ A*Real.logb 2 (2/δ)^e) :
    ((s-2 : ℕ):ℝ) ≤ e := by
  by_contra! hlt
  have hg : 0 < ((s-2 : ℕ):ℝ) - e := sub_pos.mpr hlt
  obtain ⟨t,ht,hpow⟩ := ((eventually_ge_atTop (3:ℝ)).and
    ((tendsto_rpow_atTop hg).eventually (eventually_gt_atTop (A/c)))).exists
  have hpos : 0 < t := by linarith
  let δ := 2 / (2:ℝ)^t
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/4 := by
    have h8 : (8:ℝ) ≤ 2^t := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)
      norm_num
    unfold δ
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^t)]
    linarith
  have heq : Real.logb 2 (2/δ) = t := by
    unfold δ
    rw [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0),Real.logb_rpow (by norm_num) (by norm_num)]
  have hbound := h δ hδ hd
  rw [heq] at hbound
  change A/c < t^(((s-2 : ℕ):ℝ) - e) at hpow
  rw [Real.rpow_sub hpos,Real.rpow_natCast] at hpow
  exact (not_lt_of_ge hbound) (by
    have hbad := (div_lt_div_iff₀ hc (Real.rpow_pos_of_pos hpos e)).mp hpow
    rwa [mul_comm c])

#print axioms exponent_of_growth
end Cyclic.Orders.Goal
end
