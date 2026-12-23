import OrdersShearPhase

/-! A carry need not preserve the unweighted phase. On
that branch the taper makes the starting amplitude small.
Both branches give the same estimate for the guarded scalar. -/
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


def Guard (B : ℝ) (x y : Shifts k r) (a b : ℂ) : Prop :=
  ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ∀ z, IsGrid (y-x-z) →
    ‖b-a‖ ≤ B*‖z‖ ∧ (y-x = z ∨ ‖a‖ ≤ B*‖z‖)

def rate (k r : ℕ) (B : ℝ) := 3*B + phaseRate k r B

lemma rate_ge (k r : ℕ) (hB : 1 ≤ B) : 2 ≤ rate k r B := by
  unfold rate
  linarith [phaseRate_nonneg k r hB]

lemma split_signal (a b : ℂ) (u v : ℝ) :
    ‖b*e v-a*e u‖ ≤ ‖b-a‖ + ‖a‖*‖e v-e u‖ := by
  rw [show b*e v-a*e u = (b-a)*e v + a*(e v-e u) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,phase_norm,mul_one]

theorem guarded_word (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hg : Guard B x y a b) (h : L ∈ (raw k r).model.costs Nil.Model.isAxis
      (point (nearest P) x) (point (nearest P) y)) :
    ‖b*e (evaluate P y)-a*e (evaluate P x)‖ ≤ rate k r B*L := by
  obtain ⟨ha,hb,hs⟩ := hg
  by_cases hl : L ≤ 1
  · obtain ⟨z,hz,hi,he⟩ := word_phase hB hx hy h hl
    obtain ⟨hw,hw'⟩ := hs z hi
    have h₀ := (norm_nonneg _).trans hz
    have h₁ := zero_le_one.trans hB
    have hu := mul_le_mul_of_nonneg_left hz h₁
    have hn := mul_nonneg (phaseRate_nonneg k r hB) h₀
    refine (split_signal _ _ _ _).trans ?_
    rw [rate,add_mul]
    rcases hw' with hh|hh
    · have hv := (mul_le_of_le_one_left (norm_nonneg _) ha).trans (he hh)
      linarith only [hv,hw,hu,mul_nonneg h₁ h₀]
    have hv : ‖e (evaluate P y)-e (evaluate P x)‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by rw [phase_norm,phase_norm]; norm_num)
    linarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg a),hw,hh,hu,hn]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,phase_norm,phase_norm,mul_one,mul_one]
  exact (show ‖b‖ + ‖a‖ ≤ 2 by linarith).trans
    ((rate_ge k r hB).trans (le_mul_of_one_le_right
      ((by norm_num : (0:ℝ) ≤ 2).trans (rate_ge k r hB)) (le_of_not_ge hl)))

#print axioms rate_ge
#print axioms split_signal
#print axioms guarded_word

end Cyclic.Orders.Joint.Shear
end
