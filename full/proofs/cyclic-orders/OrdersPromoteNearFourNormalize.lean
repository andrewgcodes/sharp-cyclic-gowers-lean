import OrdersPromoteNearFourLoss
import OrdersMomentsNearFourDefs

/-! Both updates have a dummy term of weight one. The sum of the two
normalizers bounds the total variation of the unnormalized weights. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector.Stability
open Finset
open scoped Classical
set_option autoImplicit false
variable {I : Type} [Fintype I] {x y : I → ℝ} {u v : I → ℂ} {r t δ : ℝ}

lemma variation (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hT : (Fintype.card I : ℝ)*t ≤ 1)
    (h : ∀ i, Loss r t (x i) (y i)) (h' : ∀ i, Loss r t (y i) (x i)) :
    ∑ i, |x i - y i| ≤ r * ((1+∑ i, x i) + (1+∑ i, y i)) := by
  have hp (i : I) : |x i - y i| ≤ r * ((x i + t) + (y i + t)) := by
    rw [abs_sub_le_iff]
    constructor
    · exact (h i : x i - y i ≤ _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (add_nonneg (hy _) ht)) hr)
    exact (h' i : y i - x i ≤ _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_nonneg (hx _) ht)) hr)
  refine (sum_le_sum (s := univ) (fun i _ => hp i)).trans ?_
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hr

lemma numerator_change (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, ‖u i‖ ≤ 1)
    (h : ∀ i, ‖u i - v i‖ ≤ δ) :
    |(∑ i, x i * (u i).re) - ∑ i, y i * (v i).re| ≤
      (∑ i, |x i - y i|) + δ * ∑ i, y i := by
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [show x i * (u i).re - y i * (v i).re =
    (x i - y i)*(u i).re + ((u i).re - (v i).re)*y i by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (hy i)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hu i)))
    (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm (u i-v i)).trans (h i)) (hy i))

lemma normalized {a b p q L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hd : 0 ≤ δ)
    (hden : |a-b| ≤ L) (hnum : |a*p-b*q| ≤ L+δ*b) (hL : L ≤ r * (a+b)) :
    |p-q| ≤ 4*r + 2*δ := by
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  have hab : (a+b) * |p-q| = |2*(a*p-b*q) - (a-b)*(p+q)| := by
    rw [← abs_of_pos (add_pos ha hb),← abs_mul]
    congr 1
    ring
  rw [hab]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hi := mul_le_mul hden ((abs_add_le p q).trans (add_le_add hp hq))
    (abs_nonneg _) ((abs_nonneg _).trans hden)
  linarith only [hi,hnum,hL,mul_nonneg hd ha.le]

lemma normalized_sum (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hp : |combine x u| ≤ 1) (hq : |combine y v| ≤ 1)
    (hd : 0 ≤ δ) (h : ∀ i, ‖u i - v i‖ ≤ δ)
    (hL : ∑ i, |x i - y i| ≤ r * ((1+∑ i, x i) + (1+∑ i, y i))) :
    |combine x u - combine y v| ≤ 4*r + 2*δ := by
  have ha := add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 by norm_num)
    (sum_nonneg (s := univ) fun i _ => hx i)
  have hb := add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 by norm_num)
    (sum_nonneg (s := univ) fun i _ => hy i)
  refine normalized ha hb hp hq hd ?_ ?_ hL
  · rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  rw [combine,combine,mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']
  exact (numerator_change hy hu h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd))

#print axioms variation
#print axioms normalized_sum
end Cyclic.Orders.NearFour.Selector.Stability
end
