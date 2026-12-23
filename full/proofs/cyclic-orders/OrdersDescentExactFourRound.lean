import OrdersDescentExactFourGuard
import OrdersCoordExactFourDefs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Split an arbitrary linear map into an integral matrix and a
matrix bounded by one in every entry. This is applied to the full
composed row in the second round. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fast
open Nil (integral)
open Finset
open scoped Classical Matrix
set_option autoImplicit false
variable {a b : ℕ}

def pair (a b : ℕ) : (Vec a × Vec b) ≃ₗ[ℝ] Vec (a+b) where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun i => x (i.castAdd b),fun j => x (j.natAdd a))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp
  right_inv x := by
    funext i
    cases i using Fin.addCases <;> simp
  map_add' x y := by funext i; cases i using Fin.addCases <;> simp
  map_smul' r x := by funext i; cases i using Fin.addCases <;> simp

lemma pair_norm (x : Vec a × Vec b) : ‖pair a b x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change ‖Fin.append x.1 x.2 i‖ ≤ _
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact (norm_le_pi_norm x.1 j).trans (norm_fst_le _)
    | right j => rw [Fin.append_right]; exact (norm_le_pi_norm x.2 j).trans (norm_snd_le _)
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Fin.append_left] using! norm_le_pi_norm (Fin.append x.1 x.2) (i.castAdd b)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [Fin.append_right] using! norm_le_pi_norm (Fin.append x.1 x.2) (i.natAdd a)

lemma pair_symm_norm (x : Vec (a+b)) : ‖(pair a b).symm x‖ = ‖x‖ := by
  rw [← pair_norm,LinearEquiv.apply_symm_apply]

lemma pair_int (x : Vec a × Vec b) : integral (pair a b x) ↔ integral x.1 ∧ integral x.2 := by
  change integral (Fin.append x.1 x.2) ↔ _
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (i.castAdd b),
      fun i => by simpa only [Fin.append_right] using h (i.natAdd a)⟩
  rintro ⟨h,k⟩ i
  cases i using Fin.addCases with
  | left j => simpa only [Fin.append_left] using h j
  | right j => simpa only [Fin.append_right] using k j

lemma pair_symm_int {x : Vec (a+b)} (h : integral x) :
    integral ((pair a b).symm x).1 ∧ integral ((pair a b).symm x).2 :=
  (pair_int _).mp (by rwa [LinearEquiv.apply_symm_apply])

def whole (L : Vec a →ₗ[ℝ] Vec b) : Vec a →ₗ[ℝ] Vec b :=
  ((LinearMap.toMatrix' L).map fun x => (⌊x⌋:ℝ)).mulVecLin

def rem (L : Vec a →ₗ[ℝ] Vec b) := L - whole L

lemma whole_int (L : Vec a →ₗ[ℝ] Vec b) {x : Vec a} (hx : integral x) :
    integral (whole L x) := by
  choose n hn using hx
  intro i
  refine ⟨∑ j, ⌊LinearMap.toMatrix' L i j⌋ * n j,?_⟩
  simp [whole,Matrix.mulVec,dotProduct,hn]

lemma rem_bound (L : Vec a →ₗ[ℝ] Vec b) (x : Vec a) :
    ‖rem L x‖ ≤ (a:ℝ)*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (a:ℝ)*‖x‖)).mpr fun i => ?_
  rw [rem,LinearMap.sub_apply,Pi.sub_apply,← LinearMap.toMatrix'_mulVec L x,whole]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => ?_)).trans_eq
    (show ∑ _ : Fin a, ‖x‖ = (a:ℝ)*‖x‖ by simp))
  rw [← sub_mul,norm_mul,Real.norm_eq_abs,← Int.fract,abs_of_nonneg (Int.fract_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (norm_le_pi_norm _ _)

#print axioms rem_bound
end Cyclic.Orders.NearFour.Exact.Fast
end
