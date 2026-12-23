import OrdersRebaseEvery

/-! A single cutoff for the sup norm of all the centered
digits. Its rate does not depend on the number of digits. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}


def window (u : Vec b) := min (max (2-8*‖u‖) 0) 1

lemma window_range (u : Vec b) : window u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

lemma window_full (hu : ‖u‖ ≤ 1/8) : window u = 1 :=
  min_eq_right (le_max_of_le_left (by linarith))

lemma window_open (hu : 0 < window u) : ‖u‖ < 1/4 := by
  have h : 0 < max (2-8*‖u‖) 0 := hu.trans_le (min_le_left _ _)
  exact lt_of_not_ge fun hh => by
    rw [max_eq_right (by linarith : 2-8*‖u‖ ≤ 0)] at h
    exact (lt_irrefl _ h)

lemma window_lip (u v : Vec b) : |window v - window u| ≤ 8*‖v-u‖ := by
  unfold window
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    ((abs_max_sub_max_le_abs _ _ 0).trans ?_) (by rw [sub_self,abs_zero]; positivity))
  rw [show 2-8*‖v‖-(2-8*‖u‖) = -(8*(‖v‖-‖u‖)) by ring,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)

#print axioms window_range
#print axioms window_full
#print axioms window_open
#print axioms window_lip

end Cyclic.Orders.Joint.Rebase
end
