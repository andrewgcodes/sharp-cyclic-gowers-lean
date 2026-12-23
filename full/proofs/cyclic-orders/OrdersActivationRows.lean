import OrdersActivationRate

/-! The two required contractions follow from vanishing of
the mixed input. The row functional for the clock can have
unbounded integral coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}
variable [Fintype I]

def outer (x : J → ℤ) (y : Fin d → ℤ) (i : J) := x i • y

lemma row_vanish (x : I → J → ℤ) (z : I → Fin d → ℤ) (u : I → ℤ)
    (h : eval (fun i => outer (x i) (z i)) u = 0) (j : J) :
    eval z (fun i => u i*x i j) = 0 := by
  simpa only [eval,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,outer,mul_smul]
    using congrFun h j

lemma contraction [Fintype J] (x : I → J → ℤ) (z : I → Fin d → ℤ) (u : I → ℤ)
    (h : eval (fun i => outer (x i) (z i)) u = 0) (q : J → ℤ) :
    eval z (fun i => u i * ∑ j, q j*x i j) = 0 := by
  have hh : (∑ j, q j • eval z (fun i => u i*x i j)) = 0 :=
    sum_eq_zero fun j _ => by rw [row_vanish x z u h j,smul_zero]
  apply Eq.trans _ hh
  simp only [eval,mul_sum,sum_smul,smul_sum,← mul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [show u i*(q j*x i j) = q j*(u i*x i j) by ring]

lemma constant (x : I → J → ℤ) (z : I → Fin d → ℤ) (u : I → ℤ)
    (h : eval (fun i => outer (x i) (z i)) u = 0) (j : J)
    (hc : ∀ i, x i j = 1) : eval z u = 0 := by
  simpa only [hc,mul_one] using row_vanish x z u h j

#print axioms contraction
end Cyclic.Orders.Joint.Activation
end
