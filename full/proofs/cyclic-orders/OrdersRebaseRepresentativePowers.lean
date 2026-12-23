import OrdersRebaseRepresentatives

/-! Add and repeat the horizontal coordinates before
computing the associated group element. The entire word
returns to the lattice exactly at the zero input. -/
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


variable [AddCommGroup I]

lemma lift_sum (hU : AffineLift U) {a b : Vec r}
    (ha : integral (a-U t)) (hb : integral (b-U t')) :
    integral (a+b-U (t+t')) := by
  have he := add_integer (add_integer ha hb) (hU t t')
  convert he using 1
  abel

theorem Represents.mul (hx : Represents F H U V t x) (hy : Represents F H U V t' y)
    (h : FaithfulPair B U V w) :
    Represents F H U V (t+t') ((combined r s).mul x y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨a',b',ha',hb',rfl⟩ := hy
  exact ⟨a+a',b+b',lift_sum h.first ha ha',lift_sum h.second hb hb',
    (Shear.joint_add F H a a' b b').symm⟩

theorem Represents.pow (hx : Represents F H U V t x) (h : FaithfulPair B U V w) (j : ℕ) :
    Represents F H U V (j • t) ((combined r s).pow x j) := by
  induction j with
  | zero =>
    rw [zero_smul,Nil.Model.pow_zero]
    exact ⟨0,0,Nil.integral_zero.sub (lift_zero h.first),
      Nil.integral_zero.sub (lift_zero h.second),(Shear.joint_zero F H).symm⟩
  | succ j ih =>
    rw [succ_nsmul,Nil.Model.pow_succ]
    exact ih.mul hx h

theorem Represents.return_iff (hx : Represents F H U V t x) (h : FaithfulPair B U V w) :
    integral x ↔ t = 0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  refine (Shear.joint_integral (X:=a) (U:=b) F H).trans ?_
  constructor
  · intro hi
    apply h.kernel
    simpa only [sub_sub_cancel] using hi.1.sub ha
  rintro rfl
  exact ⟨by simpa only [sub_add_cancel] using add_integer ha (lift_zero h.first),
    by simpa only [sub_add_cancel] using add_integer hb (lift_zero h.second)⟩

#print axioms lift_sum
#print axioms Represents.mul
#print axioms Represents.pow
#print axioms Represents.return_iff

end Cyclic.Orders.Joint.Rebase
end
