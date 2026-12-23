import OrdersShearRemainder
import OrdersFibreNearFourDefs
import GowersExtraction

/-! Combine the displacement estimate for the integer
tensor with the continuity estimate for its remainder.
The bound on the real phase is modulo an integer. -/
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


def phaseRate (k r : ℕ) (B : ℝ) := 8*((B+1)^k + residualRate k r B)

lemma phaseRate_nonneg (k r : ℕ) (hb : 1 ≤ B) : 0 ≤ phaseRate k r B := by
  have h := zero_le_one.trans hb
  unfold phaseRate residualRate
  positivity

lemma phase_turn (v u : ℝ) (m : ℤ) : ‖e v-e u‖ ≤ 8*|v-u-m| := by
  have h := NearFour.phase_lip v (u+m)
  rwa [Gowers.e_int,show v-(u+(m:ℝ)) = v-u-m by ring] at h

theorem exact_phase (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hxy : ‖y-x‖ ≤ L)
    (hm : ∃ m : ℤ, |evaluate (nearest P) y - evaluate (nearest P) x - m| ≤ (B+1)^k*L) :
    ‖e (evaluate P y) - e (evaluate P x)‖ ≤ phaseRate k r B*L := by
  obtain ⟨m,hm⟩ := hm
  refine (phase_turn _ _ m).trans ?_
  rw [phaseRate,mul_assoc,add_mul,add_comm ((B+1)^k*L)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (abs_sub_le _ (evaluate (nearest P) y - evaluate (nearest P) x) _).trans
    (add_le_add ?_ hm)
  have hr : 0 ≤ residualRate k r B := by
    have := zero_le_one.trans hB
    unfold residualRate
    positivity
  exact (variation_round hB hx hy P).trans (mul_le_mul_of_nonneg_left hxy hr)

theorem word_phase (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (h : L ∈ (raw k r).model.costs Nil.Model.isAxis
      (point (nearest P) x) (point (nearest P) y)) (hl : L ≤ 1) :
    ∃ z : Shifts k r, ‖z‖ ≤ L ∧ IsGrid (y-x-z) ∧
      (y-x = z → ‖e (evaluate P y) - e (evaluate P x)‖ ≤ phaseRate k r B*L) := by
  obtain ⟨z,hz,hi,ht⟩ := short_word hB hx h hl
  exact ⟨z,hz,hi,fun he => exact_phase hB hx hy (he.symm ▸ hz) (ht he)⟩

#print axioms phaseRate_nonneg
#print axioms phase_turn
#print axioms exact_phase
#print axioms word_phase

end Cyclic.Orders.Joint.Shear
end
