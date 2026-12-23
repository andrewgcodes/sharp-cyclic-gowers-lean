import OrdersRebaseFullPair

/-! Keep the actual horizontal lifts of a representative.
They prove that the selected representatives commute even
before passing to the quotient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm Based HasClock value combined jointPoint sensitivity)
variable {N p n C : ℕ} {I : Type} {U : I → Vec r} {V : I → Vec s} {w : I → ℂ}
variable {F : CubicForm r} {H : QuadraticForm s} {t t' : I} {x y : Vec (Shear.total r s)}


def Represents (F : CubicForm r) (H : QuadraticForm s)
    (U : I → Vec r) (V : I → Vec s) (t : I) (x : Vec (Shear.total r s)) : Prop :=
  ∃ (a : Vec r) (b : Vec s), integral (a-U t) ∧ integral (b-V t) ∧ x = jointPoint F H a b

theorem represents_point (F : CubicForm r) (H : QuadraticForm s)
    (U : I → Vec r) (V : I → Vec s) (t : I) :
    Represents F H U V t (jointPoint F H (U t) (V t)) :=
  ⟨U t,V t,by rw [sub_self]; exact Nil.integral_zero,
    by rw [sub_self]; exact Nil.integral_zero,rfl⟩

theorem Represents.coset (hx : Represents F H U V t x) :
    (combined r s).EquivMod (jointPoint F H (U t) (V t)) x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  exact Shear.joint_congr F H ha hb

theorem Represents.commute (hx : Represents F H U V t x) (hy : Represents F H U V t' y) :
    (combined r s).mul x y = (combined r s).mul y x := by
  obtain ⟨a,b,_,_,rfl⟩ := hx
  obtain ⟨a',b',_,_,rfl⟩ := hy
  rw [← Shear.joint_add,← Shear.joint_add,add_comm a a',add_comm b b']

#print axioms represents_point
#print axioms Represents.coset
#print axioms Represents.commute

end Cyclic.Orders.Joint.Rebase
end
