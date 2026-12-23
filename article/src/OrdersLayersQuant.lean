import OrdersLayersQuantPoly

/-! The dimension and raw unit-ball bound can be given in dyadic
form. One exponent simultaneously controls the chart and the
Lipschitz gain of encoding on the unit ball. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
set_option autoImplicit false

theorem chart_encode_of_unit (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ R : Raw d, R.step = k →
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ (2:ℝ)^B) →
      R.model.ChartBound ((2:ℝ)^(B^C)) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖R.encode x‖ ≤ (2:ℝ)^(B^C)*‖x‖ := by
  obtain ⟨p,_,h⟩ := chartBound_poly k hk
  refine ⟨p+1,by omega,?_⟩
  intro d B hB hd R hs hb
  have hr : 2 ≤ (2:ℝ)^B := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ B by omega)
  have hd' : (d:ℝ) ≤ (2:ℝ)^B := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self (n := B)).le
  have hp : p ≤ B^p := (Nat.lt_two_pow_self (n := p)).le.trans (Nat.pow_le_pow_left hB p)
  have he : ((2:ℝ)^B)^p ≤ (2:ℝ)^(B^(p+1)) := by
    rw [← pow_mul,pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hp)
  obtain ⟨chart,enc,_⟩ := h hr hd' R hs hb
  refine ⟨chart.mono he,?_⟩
  intro x hx
  have henc := enc 1 le_rfl x 0 hx (by simp)
  rw [R.encode_zero,sub_zero,sub_zero,one_pow,mul_one] at henc
  exact henc.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem chartBound_of_unit (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ R : Raw d, R.step = k →
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ (2:ℝ)^B) →
      R.model.ChartBound ((2:ℝ)^(B^C)) := by
  obtain ⟨C,hC,h⟩ := chart_encode_of_unit k hk
  exact ⟨C,hC,fun hB hd R hs hb => (h hB hd R hs hb).1⟩

theorem encode_bound_of_unit (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ R : Raw d, R.step = k →
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ (2:ℝ)^B) →
      ∀ x, ‖x‖ ≤ 1 → ‖R.encode x‖ ≤ (2:ℝ)^(B^C)*‖x‖ := by
  obtain ⟨C,hC,h⟩ := chart_encode_of_unit k hk
  exact ⟨C,hC,fun hB hd R hs hb => (h hB hd R hs hb).2⟩

#print axioms chartBound_of_unit
#print axioms encode_bound_of_unit
end Cyclic.Orders.Nil.Raw
end
