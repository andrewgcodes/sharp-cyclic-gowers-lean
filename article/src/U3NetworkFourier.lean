import U3NetworkSelection

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {G H : Type} [Fintype G] [Fintype H]
variable {p : ℕ} [NeZero p]

lemma entropy_collision (P : Law G) :
    1 ≤ P.avg P.mass * Real.exp P.H := by
  have h : P.avg (fun x => P.H - -Real.log (P.mass x)) ≤
      P.avg (fun x => P.mass x * Real.exp P.H - 1) := by
    apply Law.avg_mono
    intro x hx
    have h := Real.log_le_sub_one_of_pos (mul_pos hx (Real.exp_pos P.H))
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp] at h
    linarith
  rw [Law.avg_sub,Law.avg_const,Law.avg_sub,Law.avg_const,Law.avg_mul] at h
  change P.H - P.H ≤ _ at h
  linarith

def integral (P : Law G) (f : G → ℂ) := ∑ x, (P.mass x:ℂ) * f x

lemma integral_map (P : Law G) (g : G → H) (f : H → ℂ) :
    integral (P.map g) f = integral P (fun x => f (g x)) := by
  simp only [integral,Law.mass_map,Complex.ofReal_sum,sum_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma integral_prod (P : Law G) (Q : Law H) (f : G → ℂ) (g : H → ℂ) :
    integral (P.prod Q) (fun x => f x.1 * g x.2) = integral P f * integral Q g := by
  unfold integral
  rw [Fintype.sum_prod_type,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [Law.prod_mass,Complex.ofReal_mul]
  ring

def coeff (P : Law (Plane p)) (θ : Plane p) := integral P (chi θ)

lemma coeff_bound (P : Law (Plane p)) (θ : Plane p) : ‖coeff P θ‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← P.total]
  apply sum_le_sum
  intro x _
  rw [norm_mul,norm_chi,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn _)]

lemma coeff_conv (P Q : Law (Plane p)) (θ : Plane p) :
    coeff (P.conv Q) θ = coeff P θ * coeff Q θ := by
  unfold coeff Law.conv
  rw [integral_map]
  simp only [chi_add]
  exact integral_prod _ _ _ _

lemma coeff_repeat (P : Law (Plane p)) (θ : Plane p) (t u : ℕ) :
    coeff (copies P (t*u)) θ = coeff (copies P t) θ ^ u := by
  induction u with
  | zero => simp [copies,coeff,integral,Law.pure,apply_ite Complex.ofReal,ite_mul]
  | succ u ih => rw [Nat.mul_succ,copies_add,coeff_conv,ih,pow_succ]

lemma coeff_translate (P : Law (Plane p)) (θ x : Plane p) :
    coeff (translate P x) θ = chi θ x * coeff P θ := by
  unfold coeff translate
  rw [integral_map]
  simp only [integral,chi_add,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma coeff_dist (P Q : Law (Plane p)) (θ : Plane p) :
    ‖coeff P θ - coeff Q θ‖ ≤ ∑ x, |P.mass x - Q.mass x| := by
  unfold coeff integral
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,norm_chi,mul_one,Complex.norm_real,Real.norm_eq_abs]

def spectrum (P : Law (Plane p)) := univ.filter fun θ => 1/2 ≤ ‖coeff P θ‖

theorem short_phase (P : Law (Plane p)) {θ x y : Plane p} (hθ : θ ∈ spectrum P)
    (h : ∑ z, |(translate P x).mass z - (translate P y).mass z| ≤ (1:ℝ)/64) :
    ‖chi θ (x-y) - 1‖ ≤ 1/32 := by
  have he : ‖chi θ (x-y) - 1‖ = ‖chi θ x - chi θ y‖ := by
    have hu : chi θ y * conj (chi θ y) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]
    rw [chi_sub,show chi θ x * conj (chi θ y) - 1 = (chi θ x - chi θ y) * conj (chi θ y)
      by rw [sub_mul,hu],norm_mul,Complex.norm_conj,norm_chi,mul_one]
  have ht := (coeff_dist _ _ θ).trans h
  rw [coeff_translate,coeff_translate,← sub_mul,norm_mul] at ht
  have hu := mul_le_mul_of_nonneg_left (mem_filter.mp hθ).2 (norm_nonneg (chi θ x - chi θ y))
  rw [he]
  linarith

lemma coeff_sq (P : Law (Plane p)) (θ : Plane p) :
    ((‖coeff P θ‖^2:ℝ):ℂ) =
      ∑ x, ∑ y, (P.mass x:ℂ) * P.mass y * chi θ (x-y) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold coeff integral
  rw [map_sum,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,chi_sub]
  ring

theorem parseval (P : Law (Plane p)) :
    (∑ θ, ‖coeff P θ‖^2) = (p:ℝ)^2 * P.avg P.mass := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Law.avg,Complex.ofReal_sum,mul_sum]
  simp only [coeff_sq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← mul_sum,chi_orthogonal,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,
    Complex.ofReal_mul]
  ring

#print axioms parseval
#print axioms short_phase

end Cyclic.U3Network
end
