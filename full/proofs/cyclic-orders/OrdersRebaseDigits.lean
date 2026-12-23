import OrdersRebaseWindowTaper
import OrdersFibreExactFourDefs

/-! Use the actual centered integer representatives for
the low coordinates, including the unique digit at modulus one.
Their real lifts are additive modulo integers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open NearFour.Exact (center center_bound center_congruent)
variable {p N : ℕ}


def digit (x : ZMod p) : ℤ := x.val - (p:ℤ)*round (time x)

lemma digit_cast [NeZero p] (x : ZMod p) : (digit x : ZMod p) = x := by
  simp [digit]

lemma digit_real [NeZero p] (x : ZMod p) : (digit x : ℝ) = p*center x := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [digit,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,center,time,
    mul_sub,← mul_div_assoc,mul_div_cancel_left₀ _ hp]

lemma digit_zero : digit (0 : ZMod p) = 0 := by
  simp [digit,time]

abbrev Low (p : ℕ) := Fin 2 → ZMod p
abbrev JointTime (N p : ℕ) := ZMod N × Low p

def low (z : Low p) : Vec 2 := fun j => center (z j)

lemma low_zero : low (0 : Low p) = 0 := by
  funext i
  exact NearFour.Exact.center_zero p

lemma low_box (z : Low p) : ‖low z‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  exact center_bound _

theorem low_affine [NeZero p] : AffineLift (low (p:=p)) := by
  apply congruent_lift (ψ:=fun z : Low p => fun j => time (z j))
  · intro x y j
    exact AffineLift.clock (x j) (y j)
  intro x j
  obtain ⟨a,ha⟩ := center_congruent (x j)
  refine ⟨-a,?_⟩
  rw [Pi.sub_apply,Int.cast_neg,← ha,neg_sub]
  rfl

#print axioms digit_cast
#print axioms digit_real
#print axioms digit_zero
#print axioms low_zero
#print axioms low_box
#print axioms low_affine

end Cyclic.Orders.Joint.Rebase
end
