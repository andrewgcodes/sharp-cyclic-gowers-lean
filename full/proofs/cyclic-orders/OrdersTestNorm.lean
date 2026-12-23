import OrdersTestBinary

/-! The normalized chord length of a character is subadditive,
also on a sum over any finite set of indices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]

structure Signal (m : ℕ) where
  toFun : Z m → ℂ
  at_zero : toFun 0 = 1
  on_add : ∀ x y, toFun (x+y) = toFun x * toFun y
  unit : ∀ x, ‖toFun x‖ = 1

instance : CoeFun (Signal m) (fun _ => Z m → ℂ) := ⟨Signal.toFun⟩

namespace Signal

variable (f : Signal m)
def length (x : Z m) := ‖f x-1‖

lemma zero : f.length 0 = 0 := by simp [length,f.at_zero]

lemma add (x y : Z m) : f.length (x+y) ≤ f.length x + f.length y := by
  rw [length, f.on_add,show f x*f y-1=(f x-1)*f y+(f y-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,f.unit,mul_one]
  exact le_rfl

lemma neg (x : Z m) : f.length (-x) = f.length x := by
  rw [length,← mul_one ‖_‖,← f.unit x,← norm_mul,sub_mul,one_mul,← f.on_add,
    neg_add_cancel,f.at_zero,norm_sub_rev]
  rfl

lemma sub (x y : Z m) : f.length (x-y) ≤ f.length x + f.length y := by
  rw [sub_eq_add_neg]
  exact (f.add x _).trans_eq (by rw [f.neg])

omit [Fintype X] in
lemma sum (s : Finset X) (u : X → Z m) :
    f.length (∑ x ∈ s, u x) ≤ ∑ x ∈ s, f.length (u x) := by
  induction s using Finset.induction_on with
  | empty => simp [f.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (f.add _ _).trans (add_le_add le_rfl ih)

#print axioms sum
end Signal
end Cyclic.Orders.Joint.Test
end
