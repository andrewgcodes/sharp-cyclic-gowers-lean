import OrdersCoefficientsExactFourRows

/-! An offset for the twisted row mean. Cauchy–Schwarz on the
averaged shifted spectrum gives the stronger square loss. No
thresholding of the indicator spectrum is necessary. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

namespace Offset
variable {p : ℕ} [NeZero p]

def gate (S : ZMod p → Prop) (x : ZMod p) : ℂ := if S x then 1 else 0

def weight (f : ZMod p → ℂ) (l : ZMod p → ZMod p) (w : ZMod p → ℝ) (α : ZMod p) : ℝ :=
  𝔼 t, w t * ‖hat (delta t f) (l t+α)‖^2

lemma expand (f : ZMod p → ℂ) (S : ZMod p → Prop) (l t : ZMod p) :
    (𝔼 a, if S a then rowTest f a t * chi (-l) a else 0) =
      ∑ α, (↑(‖hat (delta t f) (l+α)‖^2):ℂ) * hat (gate S) (-α) := by
  have h₁ (a) : rowTest f a t * chi (-l) a =
      ∑ α, (↑(‖hat (delta t f) (l+α)‖^2):ℂ) * chi α a := by
    rw [rowTest_left,← rowTest_right]
    exact row_shift f t l a
  have h₂ (a) : (if S a then rowTest f a t * chi (-l) a else 0) =
      gate S a * (rowTest f a t * chi (-l) a) := by
    by_cases h : S a <;> simp [h,gate]
  simp only [h₂]
  simp only [h₁,mul_sum,expect_sum_comm]
  simp only [hat,mul_expect,chi_neg_left,
    starRingEnd_apply,star_star]
  exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

lemma weighted (f : ZMod p → ℂ) (S : ZMod p → Prop) (l : ZMod p → ZMod p)
    (w : ZMod p → ℝ) :
    (𝔼 t, (w t:ℂ)*(𝔼 a, if S a then rowTest f a t * chi (-(l t)) a else 0)).re =
      ∑ α, weight f l w α * (hat (gate S) (-α)).re := by
  simp only [expand,Complex.re_expect,mul_sum,Complex.re_sum,Complex.re_ofReal_mul,
    expect_sum_comm,weight,expect_mul,mul_assoc]

lemma weight_nn (f : ZMod p → ℂ) (l : ZMod p → ZMod p) {w : ZMod p → ℝ}
    (hw : ∀ t, 0 ≤ w t) (α) : 0 ≤ weight f l w α :=
  expect_nonneg (fun t _ => mul_nonneg (hw t) (sq_nonneg _))

lemma weight_unit {f : ZMod p → ℂ} (hf : Bdd f) (l : ZMod p → ZMod p)
    {w : ZMod p → ℝ} (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1) :
    ∑ α, weight f l w α ≤ 1 := by
  simp only [weight,← expect_sum_comm,← mul_sum]
  apply le_trans _ hm.le
  apply expect_le_expect
  intro t _
  apply mul_le_of_le_one_right (hw t)
  have h := spectrum_mass (delta_unit hf t)
  rw [← Equiv.sum_comp (Equiv.addLeft (l t))] at h
  exact h

lemma indicator_unit (S : ZMod p → Prop) :
    ∑ α, (hat (gate S) (-α)).re^2 ≤ 1 := by
  have hu : Bdd (gate S) := by intro x; unfold gate; split <;> simp
  have hs := spectrum_mass hu
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p))] at hs
  apply le_trans _ hs
  apply sum_le_sum
  intro i _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

lemma choose_offset {f : ZMod p → ℂ} (hf : Bdd f) (S : ZMod p → Prop)
    (l : ZMod p → ZMod p) {w : ZMod p → ℝ} (hw : ∀ y, 0 ≤ w y) (hm : (𝔼 y, w y) = 1)
    {q : ℝ} (hq : 0 < q)
    (h : q ≤ (𝔼 t, (w t:ℂ)*(𝔼 a, if S a then rowTest f a t * chi (-(l t)) a else 0)).re) :
    ∃ α, q^2 ≤ weight f l w α ∧ weight f l w α ≤ 1 := by
  let W := weight f l w
  have hn (α) : 0 ≤ W α := weight_nn _ _ hw _
  have hs : ∑ α, W α ≤ 1 := weight_unit hf l hw hm
  obtain ⟨α,hα,hmax⟩ := exists_max_image univ W univ_nonempty
  refine ⟨α,?_,(single_le_sum (fun i _ => hn i) hα).trans hs⟩
  rw [weighted] at h
  apply (pow_le_pow_left₀ hq.le h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq univ W (fun i => (hat (gate S) (-i)).re)).trans
  apply (mul_le_of_le_one_right (sum_nonneg (fun _ _ => sq_nonneg _)) (indicator_unit S)).trans
  apply le_trans _ (mul_le_of_le_one_left (hn α) hs)
  rw [sum_mul]
  exact sum_le_sum fun i hi => (sq _).le.trans (mul_le_mul_of_nonneg_left (hmax _ hi) (hn i))

end Offset

variable {p : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}

theorem offset_sq (hf : Bdd f) (S : ZMod p → Prop) (l : ZMod p → ZMod p)
    {w : ZMod p → ℝ} (hw : ∀ y, 0 ≤ w y) (hm : (𝔼 y, w y) = 1)
    {q : ℝ} (hq : 0 < q)
    (h : q ≤ (𝔼 t, (w t:ℂ)*(𝔼 a, if S a then rowTest f a t * chi (-(l t)) a else 0)).re) :
    ∃ α, q^2 ≤ 𝔼 t, w t * ‖hat (delta t f) (l t+α)‖^2 := by
  obtain ⟨α,ha,_⟩ := Offset.choose_offset hf S l hw hm hq h
  exact ⟨α,ha⟩

theorem offset (hf : Bdd f) (S : ZMod p → Prop) (l : ZMod p → ZMod p)
    {w : ZMod p → ℝ} (hw : ∀ y, 0 ≤ w y) (hm : (𝔼 y, w y) = 1)
    {q : ℝ} (hq : 0 < q)
    (h : q ≤ (𝔼 t, (w t:ℂ)*(𝔼 a, if S a then rowTest f a t * chi (-(l t)) a else 0)).re) :
    ∃ α, q^3/16 ≤ 𝔼 t, w t * ‖hat (delta t f) (l t+α)‖^2 := by
  obtain ⟨α,ha,hb⟩ := Offset.choose_offset hf S l hw hm hq h
  have hle : q ≤ 1 := by nlinarith [ha.trans hb]
  refine ⟨α,le_trans ?_ ha⟩
  rw [pow_succ,div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hle]) (sq_nonneg _)

#check offset
#print axioms offset
#print axioms offset_sq
end Cyclic.Orders.NearFour.Exact
end
