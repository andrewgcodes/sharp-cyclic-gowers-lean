import U3NetworkFourier

/-! Parseval for the convolution with one uniform summand. The uniform
factor bounds the contribution from outside the spectrum by a multiple of
the reciprocal alphabet size, regardless of the group order. -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {p t : ℕ} [NeZero p] {A : Finset (Plane p)}

lemma low_energy (Q : Law (Plane p)) (ha : A.Nonempty)
    (h : Q.H ≤ Real.log (len A) + (t:ℝ)*Real.log 2) :
    (p:ℝ)^2 ≤ (∑ θ, ‖coeff Q θ‖^2) * (len A * 2^t) := by
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log (Cube.len_pos ha),Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  have h₁ : 0 ≤ Q.avg Q.mass := by
    unfold Law.avg
    exact sum_nonneg fun x _ => mul_self_nonneg _
  have h₂ := (entropy_collision Q).trans (mul_le_mul_of_nonneg_left he h₁)
  rw [parseval,mul_assoc]
  exact le_mul_of_one_le_right (sq_nonneg _) h₂

lemma upper_single (X P : Law (Plane p)) (θ : Plane p) (t : ℕ) :
    (2:ℝ)^t * 2^t * ‖coeff ((copies X (t*t)).conv P) θ‖^2 ≤
      (if θ ∈ spectrum (copies X t) then (2:ℝ)^t * 2^t else 0) + ‖coeff P θ‖^2 := by
  split
  next _ =>
    apply le_add_of_le_of_nonneg _ (sq_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
      (coeff_bound _ _))
  next h =>
    have he : ‖coeff (copies X t) θ‖ ≤ 1/2 :=
      le_of_not_ge (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
    have h₁ : 2 * ‖coeff (copies X t) θ‖ ≤ 1 := by linarith
    have h₂ : (2:ℝ)^t * ‖coeff (copies X t) θ‖^t ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) h₁
    rw [zero_add,coeff_conv,coeff_repeat,norm_mul,norm_pow,
      show (2:ℝ)^t * 2^t * (‖coeff (copies X t) θ‖^t * ‖coeff P θ‖)^2 =
        (2^t * ‖coeff (copies X t) θ‖^t)^2 * ‖coeff P θ‖^2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h₂)

lemma upper_energy (X : Law (Plane p)) (ha : A.Nonempty) (t : ℕ) :
    (2:ℝ)^t * 2^t * (∑ θ, ‖coeff ((copies X (t*t)).conv (uniform A ha)) θ‖^2) ≤
      len (spectrum (copies X t)) * (2^t * 2^t) + (p:ℝ)^2 * (len A)⁻¹ := by
  rw [mul_sum]
  refine (sum_le_sum (fun θ _ => upper_single X (uniform A ha) θ t)).trans_eq ?_
  rw [sum_add_distrib,parseval,uniform_self]
  congr 1
  rw [← sum_filter (fun θ => θ ∈ spectrum (copies X t)) (fun _ => (2:ℝ)^t * 2^t)]
  have e : univ.filter (fun θ => θ ∈ spectrum (copies X t)) = spectrum (copies X t) := by
    ext
    simp
  rw [e,sum_const,nsmul_eq_mul]
  rfl

lemma moment_calc {B M d E N : ℝ} (hM : 0 < M) (hd : 2 ≤ d) (hN : 0 ≤ N)
    (hl : N ≤ E * (M*d)) (hu : d*d*E ≤ B*(d*d) + N*M⁻¹) :
    N / (M*(d*2)) ≤ B := by
  have hd' : 0 < d := by linarith
  have h := mul_le_mul_of_nonneg_right hu hM.le
  rw [add_mul,mul_assoc N,inv_mul_cancel₀ hM.ne',mul_one] at h
  have h' := mul_le_mul_of_nonneg_left hl hd'.le
  have h'' := mul_le_mul_of_nonneg_left hd hN
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hd'
  linarith

theorem spectrum_size (X : Law (Plane p)) (ha : A.Nonempty) (ht : 2 ≤ t)
    (h : ((copies X (t*t)).conv (uniform A ha)).H ≤
      Real.log (len A) + (t:ℝ)*Real.log 2) :
    (p:ℝ)^2 / (len A * 2^(t+1)) ≤ len (spectrum (copies X t)) := by
  have hd : (2:ℝ) ≤ 2^t := le_self_pow₀ (by norm_num) (by omega)
  rw [pow_succ]
  exact moment_calc (Cube.len_pos ha) hd (sq_nonneg _) (low_energy _ ha h)
    (upper_energy X ha t)

#print axioms spectrum_size

end Cyclic.U3Network
end
