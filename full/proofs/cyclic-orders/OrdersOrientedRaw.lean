import OrdersOrientedRelation

/-! The contribution independent of the moving letter vanishes
by zero total mass. Both remaining pair readings are exact. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

variable {V : Type} [AddCommGroup V] {k : ℕ}

theorem raw (w : Ten → ℤ) (hw : ∑ j, w j = 0)
    (f : Ten → V) (g : Fin k → Ten → V) (q q' : Ten → Fin k → V) (c : Fin k → V)
    (h : ∀ j i, f j = g i j + q j i + q' j i + c i) (i : Fin k) :
    eval f w - eval q w i - eval q' w i = eval (g i) w := by
  have hf : f = fun j => g i j + q j i + q' j i + c i := funext fun j => h j i
  have hc : eval (fun _ => c i) w = 0 := by rw [Menu.eval_constant,hw,zero_smul]
  have hh : eval f w =
      eval (g i) w + eval (fun j => q j i) w + eval (fun j => q' j i) w +
        eval (fun _ => c i) w := by
    rw [hf]
    simp only [eval,smul_add,sum_add_distrib]
  rw [hh,hc,add_zero,Menu.eval_component,Menu.eval_component]
  abel

#print axioms raw
end Cyclic.Orders.Joint.Response
end
