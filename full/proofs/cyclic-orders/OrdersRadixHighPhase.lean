import OrdersRadixHighFactor

/-! The alternating product of characters is a single
character of the alternating sum. On a full grid of supported
points every affine high input therefore gives one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}


variable [NeZero P]

lemma combine_sign (n : ℕ) (a b : ZMod P) :
    twist n (chi a b) = chi 1 (((-1 : ℤ)^n) • (a*b)) := by
  induction n with
  | zero => simp [twist,chi]
  | succ n ih => rw [twist_succ,ih,pow_succ,mul_neg_one,neg_smul,chi_neg]

lemma chi_total (f : Word k → ZMod P) (S : Finset (Word k)) :
    (∏ w ∈ S, chi 1 (f w)) = chi 1 (∑ w ∈ S, f w) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert w S hw ih => rw [prod_insert hw,sum_insert hw,ih,chi_add]

def highPhase (q : Word k → ZMod P) (z : Params k (ZMod P)) : ℂ :=
  ∏ w : Word k, twist w.card (chi (q w) (slot w z))

theorem highPhase_eq (q : Word k → ZMod P) (z : Params k (ZMod P)) :
    highPhase q z = chi 1 (alt (fun w => q w * slot w z)) := by
  simp only [highPhase,combine_sign,alt]
  exact chi_total _ _

theorem highPhase_one {q : Word (s+2) → ZMod P} (hq : low (s+1) q)
    (z : Params (s+2) (ZMod P)) : highPhase q z = 1 := by
  rw [highPhase_eq,Completion.low_self.mp (low_high hq z),chi_zero]

#print axioms combine_sign
#print axioms chi_total
#print axioms highPhase_eq
#print axioms highPhase_one

end Cyclic.Orders.Joint.Radix
end
