import OrdersRebaseDigits

/-! The centered clocks detect every nonzero low digit.
The common cutoff has value one on the inner box, and the
same lifts work on the full product with the original clock. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open NearFour.Exact (center center_bound center_congruent)
variable {p N : ℕ} [NeZero p]


theorem low_kernel (z : Low p) (hi : integral (low z)) : z = 0 := by
  have he := Nil.integral_small hi ((low_box z).trans_lt (by norm_num))
  funext j
  have hc : center (z j) = 0 := congrFun he j
  have hd : (digit (z j) : ℝ) = 0 := by rw [digit_real,hc,mul_zero]
  have hz : digit (z j) = 0 := by exact_mod_cast hd
  rw [← digit_cast (z j),hz,Int.cast_zero]
  rfl

def gate (z : Low p) : ℝ := window (low z)

lemma gate_inner {z : Low p} (h : ∀ j, |(digit (z j) : ℝ)| ≤ (p:ℝ)/8) :
    gate z = 1 := by
  apply window_full
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)).mpr fun j => ?_
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have he := h j
  rw [digit_real,abs_mul,abs_of_pos hp] at he
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_iff_right₀ hp).mp (by rw [mul_one_div]; exact he)

omit [NeZero p] in
lemma gate_zero : gate (0 : Low p) = 1 := by
  apply window_full
  rw [low_zero,norm_zero]
  norm_num

def ticks (x : JointTime N p) := low x.2

theorem ticks_affine : AffineLift (ticks (N:=N) (p:=p)) :=
  fun x y => low_affine x.2 y.2

omit [NeZero p] in
theorem ticks_taper (x y : JointTime N p) :
    Taper (ticks x) (ticks y) (gate x.2) (gate y.2) :=
  window_taper (low_box _) (low_box _)

#print axioms low_kernel
#print axioms gate_inner
#print axioms gate_zero
#print axioms ticks_affine
#print axioms ticks_taper

end Cyclic.Orders.Joint.Rebase
end
