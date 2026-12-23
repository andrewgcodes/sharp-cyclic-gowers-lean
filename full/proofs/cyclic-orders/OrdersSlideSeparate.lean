import OrdersSlideInject

/-! Recover the lift sum on an exact zero word, and
therefore all the residue digits. The padding is recovered
from the input sum itself. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {p r u : ℕ} [Fact (Nat.Prime p)]

omit [Fintype W] [Nonempty W] in
theorem separate (v : Fin r → I → ℝ) (hv : ∀ j, v j ∈ Small A s)
    (c : I → Z u) (hc : ∀ w : I → ℤ, (∀ j, eval (v j) w = 0) → eval c w = 0)
    (hz : Function.Injective (A ∘ z)) (b : Fin r → I)
    (hi : LinearIndependent (ZMod p) (fun i => reduce p (c (b i))))
    (hw : (r+1)*p+(r+1)*p ≤ 2^n) (hs : n+2 ≤ s) :
    Function.Injective (eval A ∘ word (p:=p) z b) := by
  intro x y he
  change eval A (word z b x) = eval A (word z b y) at he
  apply pad_recovery hz x y he
  apply digits hi
  have h {E : Type} [AddCommGroup E] (g : I → E) (a b : I → ℤ) :
      eval g (a-b) = eval g a - eval g b := by
    simp only [eval,Pi.sub_apply,sub_smul,sum_sub_distrib]
  rw [← sub_eq_zero,← h]
  apply hc
  intro j
  apply small_zero (hv j) ((Test.cost_sub _ _).trans
    ((Nat.add_le_add (digit_cost _ _ x) (digit_cost _ _ y)).trans hw)) hs
  rw [h,he,sub_self]

#print axioms separate
end Cyclic.Orders.Joint.Slide
end
