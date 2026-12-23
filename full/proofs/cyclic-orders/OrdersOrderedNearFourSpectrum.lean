import OrdersOrderedNearFourReal
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! The spectrum estimate for an arbitrary finite abelian target.
The entropy input and the moment bound are those of the plane case. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Torsion
open Finset
open Cube (len)
open U3Network (integral integral_map integral_prod uniform uniform_on uniform_self
  copies copies_add translate entropy_collision moment_calc loss width)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G] {a n t : ℕ} {A : Finset G}

abbrev Dual (G : Type) [AddCommGroup G] := AddChar G ℂ

lemma value_sub (θ : Dual G) (x y : G) : θ (x-y) = θ x * conj (θ y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

def coeff (P : Law G) (θ : Dual G) := integral P (θ)

lemma coeff_bound (P : Law G) (θ : Dual G) : ‖coeff P θ‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← P.total]
  apply sum_le_sum
  intro x _
  rw [norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn _)]

lemma coeff_conv (P Q : Law G) (θ : Dual G) :
    coeff (P.conv Q) θ = coeff P θ * coeff Q θ := by
  unfold coeff Law.conv
  rw [integral_map]
  simp only [AddChar.map_add_eq_mul]
  exact integral_prod _ _ _ _

lemma coeff_repeat (P : Law G) (θ : Dual G) (t u : ℕ) :
    coeff (copies P (t*u)) θ = coeff (copies P t) θ ^ u := by
  induction u with
  | zero => simp [copies,coeff,integral,Law.pure,apply_ite Complex.ofReal,ite_mul]
  | succ u ih => rw [Nat.mul_succ,copies_add,coeff_conv,ih,pow_succ]

lemma coeff_translate (P : Law G) (θ : Dual G) (x : G) :
    coeff (translate P x) θ = θ x * coeff P θ := by
  unfold coeff translate
  rw [integral_map]
  simp only [integral,AddChar.map_add_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma coeff_dist (P Q : Law G) (θ : Dual G) :
    ‖coeff P θ - coeff Q θ‖ ≤ ∑ x, |P.mass x - Q.mass x| := by
  unfold coeff integral
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs]

def spectrum (P : Law G) : Finset (Dual G) := univ.filter fun θ => 1/2 ≤ ‖coeff P θ‖

theorem short_phase (P : Law G) {θ : Dual G} {x y : G} (hθ : θ ∈ spectrum P)
    (h : ∑ z, |(translate P x).mass z - (translate P y).mass z| ≤ (1:ℝ)/64) :
    ‖θ (x-y) - 1‖ ≤ 1/32 := by
  have he : ‖θ (x-y) - 1‖ = ‖θ x - θ y‖ := by
    have hu : θ y * conj (θ y) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply,one_pow,Complex.ofReal_one]
    rw [value_sub,show θ x * conj (θ y) - 1 = (θ x - θ y) * conj (θ y)
      by rw [sub_mul,hu],norm_mul,Complex.norm_conj,AddChar.norm_apply,mul_one]
  have ht := (coeff_dist _ _ θ).trans h
  rw [coeff_translate,coeff_translate,← sub_mul,norm_mul] at ht
  have hu := mul_le_mul_of_nonneg_left (mem_filter.mp hθ).2 (norm_nonneg (θ x - θ y))
  rw [he]
  linarith

lemma coeff_sq (P : Law G) (θ : Dual G) :
    ((‖coeff P θ‖^2:ℝ):ℂ) =
      ∑ x, ∑ y, (P.mass x:ℂ) * P.mass y * θ (x-y) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold coeff integral
  rw [map_sum,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,value_sub]
  ring

theorem parseval (P : Law G) :
    (∑ θ, ‖coeff P θ‖^2) = (Fintype.card G:ℝ) * P.avg P.mass := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Law.avg,Complex.ofReal_sum,mul_sum]
  simp only [coeff_sq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,
    Complex.ofReal_mul]
  ring

lemma low_energy (Q : Law G) (ha : A.Nonempty)
    (h : Q.H ≤ Real.log (len A) + (t:ℝ)*Real.log 2) :
    (Fintype.card G:ℝ) ≤ (∑ θ, ‖coeff Q θ‖^2) * (len A * 2^t) := by
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log (Cube.len_pos ha),Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  have h₁ : 0 ≤ Q.avg Q.mass := by
    unfold Law.avg
    exact sum_nonneg fun x _ => mul_self_nonneg _
  have h₂ := (entropy_collision Q).trans (mul_le_mul_of_nonneg_left he h₁)
  rw [parseval,mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h₂

lemma upper_single (X P : Law G) (θ : Dual G) (t : ℕ) :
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

lemma upper_energy (X : Law G) (ha : A.Nonempty) (t : ℕ) :
    (2:ℝ)^t * 2^t * (∑ θ, ‖coeff ((copies X (t*t)).conv (uniform A ha)) θ‖^2) ≤
      len (spectrum (copies X t)) * (2^t * 2^t) + (Fintype.card G:ℝ) * (len A)⁻¹ := by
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

theorem spectrum_size (X : Law G) (ha : A.Nonempty) (ht : 2 ≤ t)
    (h : ((copies X (t*t)).conv (uniform A ha)).H ≤
      Real.log (len A) + (t:ℝ)*Real.log 2) :
    (Fintype.card G:ℝ) / (len A * 2^(t+1)) ≤ len (spectrum (copies X t)) := by
  have hd : (2:ℝ) ≤ 2^t := le_self_pow₀ (by norm_num) (by omega)
  rw [pow_succ]
  exact moment_calc (Cube.len_pos ha) hd (Nat.cast_nonneg _) (low_energy _ ha h)
    (upper_energy X ha t)


end Cyclic.Orders.NearFour.Torsion
end
