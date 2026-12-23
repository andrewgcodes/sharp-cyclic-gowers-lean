import OrdersShearBased

/-! Use the two tuples at one as the generator. All
the prescribed input lifts represent points on that orbit
and the clock in the first tuple gives its least period. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}


variable (F : CubicForm r) (H : QuadraticForm s)

lemma joint_zero : jointPoint F H 0 0 = 0 := by
  have he := joint_add F H 0 0 0 0
  rw [zero_add,zero_add] at he
  have hh := congrArg ((combined r s).mul ((combined r s).inv (jointPoint F H 0 0))) he
  erw [Nil.Model.inv_mul,Nil.Model.inv_mul_cancel] at hh
  exact hh.symm

lemma joint_pow (i : ℕ) :
    (combined r s).pow (jointPoint F H X U) i = jointPoint F H (i • X) (i • U) := by
  induction i with
  | zero =>
    erw [Nil.Model.pow_zero,zero_smul,zero_smul,joint_zero]
    rfl
  | succ i ih =>
    erw [Nil.Model.pow_succ,ih,← joint_add,succ_nsmul,succ_nsmul]

theorem joint_period [NeZero N] (hu : AffineLift u) (hv : AffineLift v) (hc : HasClock u) :
    (combined r s).Linear N (jointPoint F H (u 1) (v 1)) ∧
    ∀ i : ℕ, 0 < i → i < N →
      ¬Nil.integral ((combined r s).pow (jointPoint F H (u 1) (v 1)) i) := by
  constructor
  · change Nil.integral ((combined r s).pow (jointPoint F H (u 1) (v 1)) N)
    erw [joint_pow,joint_integral]
    exact ⟨full_return hu,full_return hv⟩
  intro i hi hiN
  erw [joint_pow,joint_integral]
  exact fun h => hc.no_return hu hi hiN h.1

theorem point_orbit [NeZero N] (hu : AffineLift u) (hv : AffineLift v) (x : ZMod N) :
    (combined r s).EquivMod (jointPoint F H (u x) (v x))
      ((combined r s).orbit (jointPoint F H (u 1) (v 1)) x) := by
  change (combined r s).EquivMod (jointPoint F H (u x) (v x))
    ((combined r s).pow (jointPoint F H (u 1) (v 1)) x.val)
  erw [joint_pow]
  exact joint_congr F H
    (by simpa only [ZMod.natCast_zmod_val] using multiple_grid hu x.val)
    (by simpa only [ZMod.natCast_zmod_val] using multiple_grid hv x.val)

#print axioms joint_zero
#print axioms joint_pow
#print axioms joint_period
#print axioms point_orbit

end Cyclic.Orders.Joint.Shear
end
