import OrdersUnitsNearFourQuad
import OrdersUnitsNearFourGateCost
import OrdersCoordGeometry

/-! Bounds on the residual only. Large integer parts of the gate
coefficients never occur in these estimates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical
set_option autoImplicit false
variable {r s : ℕ} {R : ℝ} {x x' : Vec r} {a : Quad r}

lemma sum_bound {m : ℕ} {f : Fin m → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ (m:ℝ) * b := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma double_bound {f : Quad r} {b : ℝ} (h : ∀ i j, |f i j| ≤ b) :
    |∑ i, ∑ j, f i j| ≤ ((r:ℝ)+1)*((r:ℝ)+1)*b := by
  rw [mul_assoc,← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  exact sum_bound fun i => sum_bound (h i)

lemma aug_bound (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (i : Fin (r+1)) : |aug x i| ≤ R := by
  cases i using Fin.cases with
  | zero => simpa only [aug_zero,abs_one]
  | succ i => exact (Nil.abs_coord_le _ i).trans hx

lemma aug_dist (x x' : Vec r) (i : Fin (r+1)) :
    |aug x i - aug x' i| ≤ ‖x-x'‖ := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => exact Nil.abs_coord_le (x-x') i

lemma Small.eval_bound (ha : Small a) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    |eval a x| ≤ ((r:ℝ)+1)*((r:ℝ)+1)*(2*R*R) := by
  have h₀ := zero_le_one.trans hR
  apply double_bound (f := fun i j => a i j * (aug x i * aug x j))
  intro i j
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (ha i j)).trans
    (mul_le_mul ((aug_bound hR hx i).trans (by linarith)) (aug_bound hR hx j)
      (abs_nonneg _) (by positivity))

lemma Small.eval_lip (ha : Small a) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R)
    {δ : ℝ} (hd : ‖x-x'‖ ≤ δ) :
    |eval a x - eval a x'| ≤ ((r:ℝ)+1)*((r:ℝ)+1)*(2*R*R)*δ := by
  have h₀ := zero_le_one.trans hR
  have hδ := (norm_nonneg _).trans hd
  simp only [eval,lin,square,← sum_sub_distrib]
  rw [mul_assoc _ (2*R*R)]
  apply double_bound (f := fun i j =>
    a i j*(aug x i*aug x j) - a i j*(aug x' i*aug x' j))
  intro i j
  rw [← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (ha i j)).trans
  rw [show aug x i*aug x j - aug x' i*aug x' j =
    aug x i*(aug x j-aug x' j)+(aug x i-aug x' i)*aug x' j by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hi := (aug_dist x x' i).trans hd
  have hj := (aug_dist x x' j).trans hd
  refine (add_le_add (mul_le_mul (aug_bound hR hx i) hj (abs_nonneg _) h₀)
    (mul_le_mul hi (aug_bound hR hx' j) (abs_nonneg _) hδ)).trans ?_
  rw [show R*δ + δ*R = 2*R*δ by ring]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hR) hδ

def correction (a : Quad r) (q : Vec s) (x : Vec r) (y : Vec s) :=
  eval a x + ∑ i, q i * y i

lemma correction_bound {q : Vec s} (ha : Small a) (hq : ∀ i, |q i| ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (z : Vec r) (y : Vec s) (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |correction a q z y| ≤ cost r s R := by
  unfold correction
  have ht : |∑ i, q i * y i| ≤ (s:ℝ)*R := by
    apply sum_bound
    intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq i)).trans ((Nil.abs_coord_le _ i).trans hy)
  refine (abs_add_le _ _).trans ((add_le_add (ha.eval_bound hR hz) ht).trans ?_)
  exact le_trans (add_le_add_left (le_add_of_nonneg_left (zero_le_one.trans hR)) _)
    (cost_envelope r s hR)

lemma correction_lip {q : Vec s} (ha : Small a) (hq : ∀ i, |q i| ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (z : Vec r) (y : Vec s) (z' : Vec r) (y' : Vec s)
    (hz : ‖z‖ ≤ R) (_hy : ‖y‖ ≤ R) (hz' : ‖z'‖ ≤ R) (_hy' : ‖y'‖ ≤ R) :
    |correction a q z y - correction a q z' y'| ≤ cost r s R * max ‖z-z'‖ ‖y-y'‖ := by
  let δ := max ‖z-z'‖ ‖y-y'‖
  have hd : 0 ≤ δ := le_max_of_le_left (norm_nonneg _)
  have ht : |∑ i, q i * (y i-y' i)| ≤ (s:ℝ)*(R*δ) := by
    apply sum_bound
    intro i
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hq i)).trans ?_
    exact (Nil.abs_coord_le (y-y') i).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_left hd hR))
  rw [correction,correction,add_sub_add_comm,← sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_add_le _ _).trans ((add_le_add (ha.eval_lip (δ:=δ) hR hz hz' (le_max_left _ _)) ht).trans ?_)
  rw [← mul_assoc (s:ℝ),← add_mul]
  apply mul_le_mul_of_nonneg_right _ hd
  exact le_trans (add_le_add_left (le_add_of_nonneg_left (zero_le_one.trans hR)) _)
    (cost_envelope r s hR)

#print axioms Small.eval_bound
#print axioms correction_lip
end Cyclic.Orders.NearFour.Gate.Compiler
end
