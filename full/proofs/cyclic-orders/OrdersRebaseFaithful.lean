import OrdersRebasePackedGuard

/-! A common guarded pair on any additive domain can carry
all the input coordinates faithfully through the first tuple.
The second tuple may have a nontrivial kernel. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm Based HasClock value combined jointPoint sensitivity)
variable {N p n C : ℕ} {I : Type} {U : I → Vec r} {V : I → Vec s} {w : I → ℂ}


structure FaithfulPair {I : Type} [AddCommGroup I] (B : ℝ)
    (U : I → Vec r) (V : I → Vec s) (w : I → ℂ) : Prop where
  common : Common B U V w
  first : AffineLift U
  second : AffineLift V
  kernel : ∀ t, integral (U t) → t = 0

lemma lift_zero [AddCommGroup I] (h : AffineLift U) : integral (U 0) := by
  simpa only [zero_add,add_sub_cancel_right] using h 0 0

lemma lift_sub [AddCommGroup I] (h : AffineLift U) (x y : I) :
    integral (U (x-y) - (U x-U y)) := by
  have hh := h (x-y) y
  rw [sub_add_cancel] at hh
  convert hh using 1
  abel

theorem FaithfulPair.separate [AddCommGroup I] (h : FaithfulPair B U V w) (x y : I) :
    integral (U x - U y) ↔ x = y := by
  constructor
  · intro hi
    apply sub_eq_zero.mp
    apply h.kernel
    simpa only [sub_add_cancel] using add_integer (lift_sub h.first x y) hi
  rintro rfl
  rw [sub_self]
  exact Nil.integral_zero

theorem packed_faithful [NeZero N] [NeZero p] {X : ZMod N → Vec r}
    {Y : ZMod N → Vec s} {W : ZMod N → ℂ} (h : Based B X Y W) :
    FaithfulPair (32*B) (packed p X) (packed p Y) (observed p W) :=
  ⟨packed_guard p h,packed_affine h.first,packed_affine h.second,packed_kernel h.clock⟩

#print axioms lift_zero
#print axioms lift_sub
#print axioms FaithfulPair.separate
#print axioms packed_faithful

end Cyclic.Orders.Joint.Rebase
end
