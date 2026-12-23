import OrdersDescentFlagCharacter

/-! Deterministic nearest-integer rounding. The second composite
uses the exact reconstruction map before it is rounded. -/
noncomputable section
namespace Cyclic.Orders.Flag.Recover
open NearFour NearFour.Exact NearFour.Exact.Fast
open Nil (integral integral_zero)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {a q : ℕ} (R : Vec a →ₗ[ℝ] Vec q) (D : Vec q →ₗ[ℝ] Vec q)

def nearest : Vec a →ₗ[ℝ] Vec q :=
  ((LinearMap.toMatrix' R).map fun x => (round x:ℝ)).mulVecLin

def error := R - nearest R

lemma nearest_int {x : Vec a} (hx : integral x) : integral (nearest R x) := by
  choose z hz using hx
  intro i
  refine ⟨∑ j, round (LinearMap.toMatrix' R i j) * z j,?_⟩
  simp [nearest,Matrix.mulVec,dotProduct,hz]

lemma error_bound (x : Vec a) : ‖error R x‖ ≤ (a:ℝ)*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (a:ℝ)*‖x‖)).mpr fun i => ?_
  rw [error,LinearMap.sub_apply,Pi.sub_apply,← LinearMap.toMatrix'_mulVec R x,nearest]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => ?_)).trans_eq
    (show ∑ _ : Fin a, ‖x‖ = (a:ℝ)*‖x‖ by simp))
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((abs_sub_round _).trans (by norm_num))).trans (norm_le_pi_norm _ _)

def adjust : Raw a q ≃ₗ[ℝ] Raw a q where
  toFun x := (x.1,x.2.1-error R x.1,x.2.2-error D x.2.1-error ((nearest D).comp R) x.1)
  invFun y := (y.1,y.2.1+error R y.1,
    y.2.2+error ((nearest D).comp R) y.1+error D (y.2.1+error R y.1))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]; congr 1; abel_nf
  map_smul' t x := by simp [smul_sub]

def pack : Raw a q ≃ₗ[ℝ] Vec (size a q) := (adjust R D).trans (flatten a q)

/-- An integral first row and both integral residuals imply an
integral encoded tuple, even when the intermediate values are huge. -/
lemma pack_int {x : Raw a q} (hx : integral x.1)
    (hω : integral (x.2.1 - R x.1)) (hd : integral (x.2.2 - D x.2.1)) :
    integral (pack R D x) := by
  apply (flatten_int (adjust R D x)).mpr
  refine ⟨hx,?_,?_⟩
  · change integral (x.2.1 - error R x.1)
    rw [error,LinearMap.sub_apply,sub_sub_eq_add_sub,add_sub_right_comm]
    exact Guard.iadd hω (nearest_int _ hx)
  change integral (x.2.2 - error D x.2.1 - error ((nearest D).comp R) x.1)
  rw [error,error,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply]
  convert Guard.iadd (Guard.iadd hd (nearest_int D hω))
    (nearest_int ((nearest D).comp R) hx) using 1
  rw [map_sub]
  abel

lemma pack_bound (x : Raw a q) : ‖pack R D x‖ ≤ scale a q * ‖x‖ := by
  have hx := norm_fst_le x
  have hω := (norm_fst_le x.2).trans (norm_snd_le x)
  have hd := (norm_snd_le x.2).trans (norm_snd_le x)
  have ha (F : Vec a →ₗ[ℝ] Vec q) := (error_bound F x.1).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  have hb := (error_bound D x.2.1).trans (mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _))
  change ‖flatten a q (adjust R D x)‖ ≤ _
  rw [flatten_norm,Prod.norm_def,Prod.norm_def]
  refine max_le (hx.trans (le_mul_of_one_le_left (norm_nonneg _) (scale_one _ _))) (max_le ?_ ?_)
  · exact (norm_sub_le x.2.1 (error R x.1)).trans
      ((add_le_add hω (ha R)).trans (by unfold scale; nlinarith [norm_nonneg x]))
  refine (norm_sub_le (x.2.2-error D x.2.1) (error ((nearest D).comp R) x.1)).trans ?_
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hd hb)) (ha _)).trans_eq
    (by unfold scale; ring)

#print axioms pack_int
#print axioms pack_bound
end Cyclic.Orders.Flag.Recover
end
