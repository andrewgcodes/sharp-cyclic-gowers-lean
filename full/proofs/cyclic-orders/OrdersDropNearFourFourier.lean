import OrdersDropNearFourDefs
import U3NetworkMoment
import SharpCoordChar

/-! Parseval, spectrum count and variation estimates for an arbitrary
product of cyclic groups, without any dimension loss. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract
open Cube (len)
open U3Network (integral integral_map integral_prod uniform uniform_on uniform_self)
open scoped ComplexConjugate

variable {p d : ℕ} [NeZero p]

def coeff (P : Law (Grid p d)) (θ : Grid p d) := integral P (char θ)

lemma coeff_bound (P : Law (Grid p d)) (θ : Grid p d) : ‖coeff P θ‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← P.total]
  apply sum_le_sum
  intro x _
  rw [norm_mul,norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn _)]

lemma coeff_conv (P Q : Law (Grid p d)) (θ : Grid p d) :
    coeff (P.conv Q) θ = coeff P θ * coeff Q θ := by
  unfold coeff Law.conv
  rw [integral_map]
  simp only [char_add]
  exact integral_prod _ _ _ _

lemma coeff_power (P : Law (Grid p d)) (θ : Grid p d) (m : ℕ) :
    coeff (convPow P m) θ = coeff P θ ^ m := by
  induction m with
  | zero => simp [convPow,coeff,integral,Law.pure,apply_ite Complex.ofReal,ite_mul]
  | succ m ih => rw [convPow,coeff_conv,ih,pow_succ]

lemma coeff_sq (P : Law (Grid p d)) (θ : Grid p d) :
    ((‖coeff P θ‖^2:ℝ):ℂ) =
      ∑ x, ∑ y, (P.mass x:ℂ) * P.mass y * char θ (x-y) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold coeff integral
  rw [map_sum,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [map_mul,Complex.conj_ofReal,char_sub]
  ring

theorem parseval (P : Law (Grid p d)) :
    (∑ θ, ‖coeff P θ‖^2) = (Fintype.card (Grid p d):ℝ) * P.avg P.mass := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Law.avg,Complex.ofReal_sum,mul_sum]
  simp only [coeff_sq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← mul_sum,char_sum,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,
    Complex.ofReal_mul]
  ring

lemma arc_coeff (Ω : Finset (Grid p d)) (hΩ : Ω.Nonempty) (x : Grid p d)
    (h : ∀ θ ∈ Ω, ‖char θ x - 1‖ ≤ 1/2) :
    1/2 ≤ ‖coeff (uniform Ω hΩ) x‖ := by
  let P := uniform Ω hΩ
  have he : coeff P x - 1 = ∑ θ, (P.mass θ : ℂ) * (char θ x - 1) := by
    simp only [coeff,integral,mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,
      P.total,Complex.ofReal_one]
    exact congrArg (fun z : ℂ => z-1) (sum_congr rfl (fun θ _ => by rw [char_comm x θ]))
  have hm : ‖coeff P x - 1‖ ≤ 1/2 := by
    rw [he]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (P.avg_of_le (f := fun θ => ‖char θ x - 1‖)
      (fun θ hθ => h θ (uniform_on hΩ θ hθ)))
    unfold Law.avg
    exact le_of_eq (sum_congr rfl (fun θ _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn _)]))
  have ht := norm_sub_norm_le (1:ℂ) (coeff P x)
  rw [norm_one,norm_sub_rev] at ht
  change 1/2 ≤ ‖coeff P x‖
  linarith

theorem arc_count (Ω T : Finset (Grid p d))
    (hs : ∀ θ ∈ Ω, ∀ x ∈ T, ‖char θ x - 1‖ ≤ 1/2) :
    len T * len Ω ≤ 4 * (Fintype.card (Grid p d):ℝ) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simp [len]
  have he : len T * (1/2:ℝ)^2 ≤ ∑ x, ‖coeff (uniform Ω hΩ) x‖^2 := by
    calc
      _ = ∑ _ ∈ T, (1/2:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ ∑ x ∈ T, ‖coeff (uniform Ω hΩ) x‖^2 :=
        sum_le_sum (fun x hx => pow_le_pow_left₀ (by norm_num)
          (arc_coeff Ω hΩ x (fun θ hθ => hs θ hθ x hx)) 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [parseval,uniform_self,← div_eq_mul_inv,le_div_iff₀ (Cube.len_pos hΩ)] at he
  linarith



def spectrum (P : Law (Grid p d)) := univ.filter fun θ => 1/2 ≤ ‖coeff P θ‖

lemma near (P : Law (Grid p d)) {θ v : Grid p d} (hθ : θ ∈ spectrum P)
    (h : (∑ x, |P.mass (x+v) - P.mass x|) ≤ 1/3) :
    ‖char θ v - 1‖ ≤ 2/3 := by
  have he : coeff P θ = ∑ x, (P.mass (x+v) : ℂ) * char θ (x+v) :=
    (Equiv.sum_comp (Equiv.addRight v) (fun x => (P.mass x:ℂ) * char θ x)).symm
  have hm : coeff P θ * char θ v - coeff P θ =
      ∑ x, ((P.mass x-P.mass (x+v):ℝ):ℂ) * char θ (x+v) := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    rw [← he]
    congr 1
    simp only [coeff,integral,sum_mul,char_add,mul_assoc]
  have hl : ‖coeff P θ * (char θ v-1)‖ ≤ 1/3 := by
    rw [mul_sub,mul_one,hm]
    apply (norm_sum_le _ _).trans
    exact le_trans (sum_le_sum (fun _ _ => le_of_eq (by
      rw [norm_mul,norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]))) h
  rw [norm_mul] at hl
  have hh := mul_le_mul_of_nonneg_right (mem_filter.mp hθ).2 (norm_nonneg (char θ v-1))
  linarith

lemma upper_single (P : Law (Grid p d)) (θ : Grid p d) (m : ℕ) :
    (2:ℝ)^m * 2^m * ‖coeff (convPow P m) θ‖^2 ≤
      (if θ ∈ spectrum P then (2:ℝ)^m * 2^m else 0) + 1 := by
  split
  next =>
    apply le_add_of_le_of_nonneg _ (by norm_num)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (coeff_bound _ _))
  next h =>
    have he : ‖coeff P θ‖ ≤ 1/2 := le_of_not_ge (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
    rw [zero_add,coeff_power,norm_pow,←sq,←mul_pow,←mul_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))

lemma upper_energy (P : Law (Grid p d)) (m : ℕ) :
    (2:ℝ)^m * 2^m * (∑ θ, ‖coeff (convPow P m) θ‖^2) ≤
      len (spectrum P)*(2^m*2^m) + (Fintype.card (Grid p d):ℝ) := by
  rw [mul_sum]
  refine (sum_le_sum (fun θ _ => upper_single P θ m)).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun θ => θ ∈ spectrum P) = spectrum P by
    ext; simp]
  simp [len]

lemma arc_bound (P : Law (Grid p d)) {m : ℕ} (hm : 1 ≤ m)
    (hH : (convPow P m).H ≤ (m:ℝ)*Real.log 2)
    (T : Finset (Grid p d)) (hs : ∀ θ ∈ spectrum P, ∀ x ∈ T, ‖char θ x-1‖ ≤ 1/2) :
    T.card ≤ 2^(m+3) := by
  let Q := convPow P m
  let N : ℝ := Fintype.card (Grid p d)
  have hN : 0 < N := by unfold N; positivity
  have hu : 1 ≤ Q.avg Q.mass * 2^m := by
    have hx : Real.exp Q.H ≤ (2:ℝ)^m := by
      apply (Real.exp_le_exp.mpr hH).trans_eq
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact (U3Network.entropy_collision Q).trans (mul_le_mul_of_nonneg_left hx
      (Q.le_avg (fun x _ => Q.nn x)))
  have hd : (2:ℝ) ≤ 2^m := le_self_pow₀ (by norm_num) (by omega)
  have hl : N ≤ (∑ θ, ‖coeff Q θ‖^2) * ((1:ℝ) * 2^m) := by
    rw [parseval,one_mul,mul_assoc]
    exact le_mul_of_one_le_right hN.le hu
  have he : N / ((1:ℝ)*(2^m*2)) ≤ len (spectrum P) :=
    U3Network.moment_calc (by norm_num) hd hN.le hl (by simpa only [inv_one,mul_one] using upper_energy P m)
  have h := (mul_le_mul_of_nonneg_left he (Cube.len_nonneg T)).trans (arc_count _ _ hs)
  have hb : len T ≤ 2^(m+3) := by
    rw [one_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    apply le_of_mul_le_mul_right _ hN
    change len T*N ≤ 2^(m+3)*N
    refine h.trans_eq ?_
    rw [pow_add]
    unfold N; ring
  unfold len at hb
  exact_mod_cast hb

end Extract
end Cyclic.Orders.NearFour
end
