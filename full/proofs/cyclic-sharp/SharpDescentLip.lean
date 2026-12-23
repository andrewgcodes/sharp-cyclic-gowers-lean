import SharpDescentBasis
import U3CoordTest
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Every finite trigonometric readout is Lipschitz on the target torus.
The estimate here records its actual frequency cost. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open UnitAddTorus Finset MeasureTheory
open scoped NNReal
set_option autoImplicit false

variable {d e : ℕ}

lemma phase_circle (x : UnitAddCircle) :
    ‖(AddCircle.toCircle x : ℂ) - 1‖ ≤ 8 * ‖x‖ := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖(AddCircle.toCircle (t:UnitAddCircle):ℂ) - 1‖ ≤ 8 * ‖(t:UnitAddCircle)‖
  have he : (AddCircle.toCircle (t:UnitAddCircle):ℂ) = Gowers.e (t-round t) := by
    rw [← Gowers.e_int (t-round t) (round t),sub_add_cancel,← fourier_one,fourier_coe_apply,
      Gowers.e,Int.cast_one,Complex.ofReal_one,div_one,mul_one]
  rw [he,AddCircle.norm_eq,inv_one,one_mul,mul_one]
  simpa [Gowers.e] using U3.phase_lip (t-round t) 0

lemma char_lip (k : Z d) (x y : Torus d) :
    ‖mFourier k x - mFourier k y‖ ≤ (8 * ∑ j, ‖k j‖) * dist x y := by
  have he : mFourier k x - mFourier k y = (mFourier k (x-y) - 1) * mFourier k y := by
    rw [sub_mul,one_mul,← torus_char_add,sub_add_cancel]
  have h₁ : ‖mFourier k y‖ ≤ 1 := ((mFourier k).norm_coe_le_norm _).trans_eq mFourier_norm
  rw [he,norm_mul,mul_assoc]
  apply (mul_le_of_le_one_right (norm_nonneg _) h₁).trans
  rw [character_dot]
  apply (phase_circle _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [Pi.sub_apply]
  apply (norm_zsmul_le _ _).trans
  rw [← dist_eq_norm_sub]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (norm_nonneg _)

def bound (W : Finset (Z d)) (c : Poly d) (u : Z d → Z e) : ℝ :=
  ∑ k ∈ W, ‖c k‖ * (8 * ∑ j, ‖u k j‖)

lemma bound_nonneg (W : Finset (Z d)) (c : Poly d) (u : Z d → Z e) :
    0 ≤ bound W c u := sum_nonneg fun _ _ => by positivity

theorem reduce_lip (W : Finset (Z d)) (c : Poly d) (u : Z d → Z e) (x y : Torus e) :
    ‖reduce W c u x - reduce W c u y‖ ≤ bound W c u * dist x y := by
  rw [reduce,reduce,← sum_sub_distrib,bound,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (char_lip _ _ _) (norm_nonneg _)

theorem readout_lip (W : Finset (Z d)) (c : Poly d) (u : Z d → Z e) :
    LipschitzWith ⟨bound W c u,bound_nonneg W c u⟩ (fun x => Coord.clip (reduce W c u x / 2)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm_sub]
  apply (Coord.clip_contract _ _).trans
  rw [← sub_div,norm_div,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (reduce_lip W c u x y)

#print axioms char_lip
#print axioms readout_lip

end Cyclic.Sharp.Readout
