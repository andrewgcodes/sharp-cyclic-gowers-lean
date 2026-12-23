import OrdersShearRepeat

/-! Use one amplitude for a pair of phases. A carry in
either input makes the shared amplitude small. In the
other case the two phase errors simply add. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}
open Gowers
open Control.Period (phase_norm)
variable {L : ℝ} {a b : ℂ}
variable {l s : ℕ} {Q : Coefficients l s} {x' y' : Shifts l s} {M : ℝ}


def JointGuard (B : ℝ) (x y : Shifts k r) (x' y' : Shifts l s) (a b : ℂ) : Prop :=
  ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ∀ z z', IsGrid (y-x-z) → IsGrid (y'-x'-z') →
    ‖b-a‖ ≤ B*max ‖z‖ ‖z'‖ ∧ ((y-x = z ∧ y'-x' = z') ∨ ‖a‖ ≤ B*max ‖z‖ ‖z'‖)

def jointRate (k r l s : ℕ) (B : ℝ) := 3*B + (phaseRate k r B + phaseRate l s B)

lemma jointRate_ge (k r l s : ℕ) (hB : 1 ≤ B) : 2 ≤ jointRate k r l s B := by
  unfold jointRate
  linarith [phaseRate_nonneg k r hB,phaseRate_nonneg l s hB]

lemma sum_phases (u v u' v' : ℝ) :
    ‖e (v+v') - e (u+u')‖ ≤ ‖e v - e u‖ + ‖e v' - e u'‖ := by
  rw [NearFour.phase_sum,NearFour.phase_sum]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (e u * e v') _).trans_eq ?_
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,phase_norm,phase_norm,mul_one,one_mul]

lemma common_weight {u v C : ℝ} (ha : ‖a‖ ≤ 1) (hB : 0 ≤ B) (hl : 0 ≤ L)
    (hC : 0 ≤ C) (hw : ‖b-a‖ ≤ B*L) (hp : ‖e v - e u‖ ≤ C*L ∨ ‖a‖ ≤ B*L) :
    ‖b*e v-a*e u‖ ≤ (3*B+C)*L := by
  refine (split_signal _ _ _ _).trans ?_
  rw [add_mul]
  rcases hp with he|he
  · have hh := (mul_le_of_le_one_left (norm_nonneg _) ha).trans he
    linarith only [hh,hw,mul_nonneg hB hl]
  have hv : ‖e v-e u‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [phase_norm,phase_norm]; norm_num)
  linarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg a),hw,he,mul_nonneg hC hl]

#print axioms jointRate_ge
#print axioms sum_phases
#print axioms common_weight

end Cyclic.Orders.Joint.Shear
end
