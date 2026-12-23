import OrdersRebaseJointRate

/-! The original clock and two low clocks are independent.
A nonnegative word returns exactly when the corresponding
three exponents are divisible by their own moduli. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
open Shear (CubicForm QuadraticForm combined jointPoint total)
variable {N p n C d r s : ℕ} {B : ℝ}
variable {U : JointTime N p → Vec r} {V : JointTime N p → Vec s}
variable {w : JointTime N p → ℂ} {F : CubicForm r} {H : QuadraticForm s}


def mainAxis (N p : ℕ) : JointTime N p := (1,0)
def lowFirst (N p : ℕ) : JointTime N p := (0,![1,0])
def lowSecond (N p : ℕ) : JointTime N p := (0,![0,1])

def atTime (N p i j k : ℕ) : JointTime N p := (i,![(j:ZMod p),k])

lemma time_sum (N p i j k : ℕ) :
    i • mainAxis N p + j • lowFirst N p + k • lowSecond N p = atTime N p i j k := by
  apply Prod.ext
  · simp [mainAxis,lowFirst,lowSecond,atTime,nsmul_eq_mul]
  apply funext
  rw [Fin.forall_fin_two]
  simp [mainAxis,lowFirst,lowSecond,atTime,nsmul_eq_mul]

lemma atTime_zero (N p i j k : ℕ) :
    atTime N p i j k = 0 ↔ N ∣ i ∧ p ∣ j ∧ p ∣ k := by
  rw [← ZMod.natCast_eq_zero_iff i N,← ZMod.natCast_eq_zero_iff j p,
    ← ZMod.natCast_eq_zero_iff k p]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg (fun z : JointTime N p => z.2 0) h,
      congrArg (fun z : JointTime N p => z.2 1) h⟩
  rintro ⟨hi,hj,hk⟩
  apply Prod.ext
  · exact hi
  exact funext (Fin.forall_fin_two.mpr ⟨hj,hk⟩)

lemma atTime_val [NeZero N] [NeZero p] (x : ZMod N) (z : Low p) :
    atTime N p x.val (z 0).val (z 1).val = (x,z) := by
  apply Prod.ext
  · exact ZMod.natCast_zmod_val x
  apply funext
  exact Fin.forall_fin_two.mpr ⟨ZMod.natCast_zmod_val _,ZMod.natCast_zmod_val _⟩

#print axioms time_sum
#print axioms atTime_zero
#print axioms atTime_val

end Cyclic.Orders.Joint.Rebase
end
