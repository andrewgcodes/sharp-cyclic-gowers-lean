import OrdersLayersQuantIterate
import OrdersQuantDefs

/-! A polynomial chart estimate in the original product bound and
the dimension, with constants depending on the step alone. -/
noncomputable section
namespace Cyclic.Orders.Nil
open LineBound
set_option autoImplicit false
variable {d k a T : ℕ} {M : ℝ}

namespace LineBound

lemma Poly.lip_power {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Vec d}
    (hf : Poly k f) (hm : 1 ≤ M) (hl : lipCost k ≤ M)
    (hb : Ball f (M^a)) (ha : a ≤ T) (r : ℝ) (hr : 1 ≤ r)
    (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x - f y‖ ≤ M^(1+T)*r^k*‖x-y‖ := by
  have hm' := zero_le_one.trans hm
  have hr' := zero_le_one.trans hr
  refine (hf.lip (pow_nonneg hm' _) hb hr x y hx hy).trans ?_
  rw [pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hl (pow_le_pow_right₀ hm ha)
      (pow_nonneg hm' _) hm') (pow_nonneg hr' _)) (norm_nonneg _)

end LineBound

namespace Raw

theorem chartBound_poly_all (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} {B : ℝ}, 2 ≤ B → (d:ℝ) ≤ B →
      ∀ R : Raw d, R.step = k → (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ B) →
      R.model.ChartBound (B^C) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖R.encode x - R.encode y‖ ≤ B^C * r^k * ‖x-y‖) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖R.decode x - R.decode y‖ ≤ B^C * r^k * ‖x-y‖) := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (max (cost k) (lipCost k))
    (by norm_num : (1:ℝ) < 2)
  let T := enc k k + dec k + product k + inverse k
  have hL' : 1 ≤ L := by
    by_contra! h
    rw [show L = 0 by omega,pow_zero] at hL
    exact (cost_one k).not_gt ((le_max_left _ _).trans_lt hL)
  refine ⟨L*(1+T),Nat.succ_le_of_lt (by positivity),?_⟩
  intro d B hB hd R hs hb
  have h1 : 1 ≤ B := by linarith
  have hB' : B ≤ B^L := by simpa only [pow_one] using pow_le_pow_right₀ h1 hL'
  have hm := h1.trans hB'
  have hm2 := hB.trans hB'
  have hmax := hL.le.trans (pow_le_pow_left₀ (by norm_num) hB L)
  obtain ⟨hc,hl⟩ := max_le_iff.mp hmax
  have hr (x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖R.mul x y‖ ≤ B^L :=
    (hb x y hx hy).trans hB'
  have he := R.encode_ball hs hm hc (hd.trans hB') hr
  have hdec := R.decode_ball hs hm2 hc he
  have ho := R.op_ball hs hm2 hc hr he hdec
  have hi := R.inv_ball hs hm2 hc ho
  rw [pow_mul]
  refine ⟨⟨one_le_pow₀ hm,?_,?_⟩,?_,?_⟩
  · intro r hr x y x' y' hx hy hx' hy'
    have hxy : ‖(x,y)‖ ≤ r := by rw [Prod.norm_def]; exact max_le hx hy
    have hxy' : ‖(x',y')‖ ≤ r := by rw [Prod.norm_def]; exact max_le hx' hy'
    have h := (R.op_poly hs).lip_power hm hl ho (show product k ≤ T by unfold T; omega)
      r hr _ _ hxy hxy'
    rw [model_step,hs]
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub] using h
  · rw [model_step,hs]
    exact (R.inv_poly hs).lip_power hm hl hi (by unfold T; omega)
  · exact (R.encode_poly hs).lip_power hm hl he (by unfold T; omega)
  · exact (R.decode_poly hs).lip_power hm hl hdec (by unfold T; omega)

theorem chartBound_poly (k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} {B : ℝ}, 2 ≤ B → (d:ℝ) ≤ B →
      ∀ R : Raw d, R.step = k → (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ B) →
      R.model.ChartBound (B^C) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖R.encode x - R.encode y‖ ≤ B^C * r^k * ‖x-y‖) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖R.decode x - R.decode y‖ ≤ B^C * r^k * ‖x-y‖) :=
  chartBound_poly_all k

#print axioms chartBound_poly_all
#print axioms chartBound_poly
end Raw
end Cyclic.Orders.Nil
end
