import OrdersRebaseAdditive

/-! Bound the augmented tuple and its coordinate
projections in the sup norm. The slope and the offset
may have arbitrary size before rounding. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {z : Vec (r+(b+1))} {δ : ℝ}


theorem augment_norm (hb : b ≤ 2) (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (hu : ‖u‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖augment R a c x u‖ ≤ B + 3/2 := by
  have h := adjusted_norm (R:=R) (a:=a) (c:=c) hb hx hu
  have hd : ‖u-c‖ ≤ B+3/2 := (norm_sub_le _ _).trans (by linarith)
  refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ B+3/2)).mpr ?_
  intro i
  unfold augment
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact (norm_le_pi_norm _ j).trans h
  | right j =>
    rw [Fin.append_right]
    cases j using Fin.addCases with
    | left l =>
      rw [Fin.append_left]
      exact (norm_le_pi_norm _ l).trans hd
    | right l =>
      rw [Fin.append_right,norm_one]
      linarith

lemma first_norm (z : Vec (r+(b+1))) : ‖firstPart r b z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm z (Fin.castAdd (b+1) i)

lemma clock_norm (z : Vec (r+(b+1))) : ‖clockPart r b z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    norm_le_pi_norm z (Fin.natAdd r (Fin.castAdd 1 i))

lemma last_norm (z : Vec (r+(b+1))) : ‖lastPart r b z‖ ≤ ‖z‖ :=
  norm_le_pi_norm z (Fin.natAdd r (Fin.natAdd b (0:Fin 1)))

def undoStep (R : Fin r → Vec b) (z : Vec (r+(b+1))) :=
  firstPart r b z + residual R (clockPart r b z)

lemma undoStep_norm (hb : b ≤ 2) (hz : ‖z‖ ≤ δ) :
    ‖undoStep R z‖ ≤ 2*δ := by
  rw [undoStep,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((first_norm z).trans hz)
    ((residual_norm hb R _).trans ((clock_norm z).trans hz)))

#print axioms augment_norm
#print axioms first_norm
#print axioms clock_norm
#print axioms last_norm
#print axioms undoStep_norm

end Cyclic.Orders.Joint.Rebase
end
