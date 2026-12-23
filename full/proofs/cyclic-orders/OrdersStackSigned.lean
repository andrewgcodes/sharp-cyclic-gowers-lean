import OrdersStackCases

/-! Pass a word through one actual defect. Eligibility
is checked at the endpoints. Their labels cancel before the
coefficient length is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}



variable [AddCommGroup H] {f : I → H → ℝ} (F : Family n W e f)

def discrepancy (a b : I) :=
  f a + f b - f (a+b) - F.P (F.id a b) - (F.value a b ∘ F.label a b)

omit [Fintype H] [Fintype I] in
lemma bounded (a b : I) (x : H) : IBox (n+e) W (discrepancy F a b x) := F.defect a b x

omit [Fintype I] in
lemma charge (a b : I) (w : Formal H) (hw : w.length ≤ 2^m)
    (hv : w.Valid (F.label a b)) :
    IBox (m+1+(n+e)) W (w.eval (f a) + w.eval (f b) -
      w.eval (f (a+b)) - w.eval (F.P (F.id a b))) := by
  have hc : cost (net w) ≤ 2^(m+1) :=
    (net_mass w).trans ((Nat.mul_le_mul_right 2 hw).trans_eq (pow_succ _ _).symm)
  have h := Wide.grouped (bounded F a b) hc
  have ht : w.eval (F.value a b ∘ F.label a b) = 0 :=
    hv.eval_eq_zero _ (fun x y he => congrArg (F.value a b) he)
  rw [net_eval,discrepancy,Formal.eval_sub_fun,ht,sub_zero,
    Formal.eval_sub_fun,Formal.eval_sub_fun,Formal.eval_add_fun] at h
  exact h

#print axioms charge
end Cyclic.Orders.Joint.Stack
end
