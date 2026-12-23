import OrdersCrossingAverage
import GowersShift

/-! Carry both kernels through the squared
estimate. Averaging the auxiliary variable only after
taking a pointwise absolute value would discard its norm. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open NearFour.Exact.Weyl (exchange expand_weighted form gram_square orient orient_norm orient_mul)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]
  {w : T → ℝ} {a : T → ℂ} (K : T → T → ℂ)


def score (w : T → ℝ) (F : T → X → ℂ) :=
  𝔼 i, 𝔼 j, w i*w j*‖gramEntry F i j‖*‖kernelEntry K w i j‖

theorem retained [Nonempty X] (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1)
    (ha : ∀ i, ‖a i‖ ≤ w i) (F : T → X → ℂ) (hf : ∀ i x, ‖F i x‖ ≤ 1) :
    ‖𝔼 i, 𝔼 j, a i * conj (a j) * (K i j * gramEntry F i j)‖^2 ≤ score K w F := by
  have hb (x i) : ‖modulate a F x i‖ ≤ w i := by
    rw [modulate,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf i x)).trans (ha i)
  rw [expand_form]
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K:=ℂ)) 2).trans ?_
  refine (expect_power (fun x => ‖form (modulate a F x) K‖) (fun _ => norm_nonneg _)
    (by decide : 0 < 2)).trans ?_
  refine (expect_le_expect (fun x _ => form_cs K hw hm (hb x))).trans ?_
  have hp : 0 ≤ 𝔼 x, 𝔼 v, w v * ‖𝔼 i, modulate a F x i * K i v‖^2 :=
    expect_nonneg fun _ _ => expect_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hp,← Complex.norm_real,expand_average,score]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect ?_)
  intro i _
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect ?_)
  intro j _
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (ha i) (ha j) (norm_nonneg _) (hw _)) (norm_nonneg _)) (norm_nonneg _)

#print axioms retained

end Cyclic.Orders.Joint.Crossing
end
