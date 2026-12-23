import OrdersFractionFreeze
import OrdersPromoteExactFour

/-! Separate the label exponent from the exponent
of the test radius. The gap of one unit is fixed while the
input exponent can be as large as needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


class Scale where
  degree : ℕ
  lower : 8 ≤ degree

variable [Scale]

abbrev labelExp := Scale.degree
abbrev wordExp := labelExp+1
abbrev entropyExp := labelExp+wordExp

lemma label_lower : 8 ≤ labelExp := Scale.lower
lemma word_lower : 9 ≤ wordExp := Nat.succ_le_succ label_lower

open Halve.Rates in
theorem parameters {A t : ℕ} (ht : 2^20 ≤ t) (ha : A ≤ t) :
    ∃ m : ℕ, 20 ≤ m ∧ A*t^entropyExp ≤ 2^(18*(m+1)) ∧
      2^(9*m) ≤ t^wordExp ∧ t^wordExp ≤ 2^(9*m+9) ∧
      horizon (A*t^entropyExp) ≤ (2*wordExp+1)*t^labelExp := by
  let H := t^wordExp
  let m := Nat.log 2 H / 9
  have hp : 0 < t := by omega
  have hH : 2^180 ≤ H := by
    change (2:ℕ)^(20*9) ≤ t^wordExp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ht 9).trans (Nat.pow_le_pow_right hp word_lower)
  have hlog := Nat.le_log_of_pow_le (by decide) hH
  have hl : 2^(9*m) ≤ H :=
    (Nat.pow_le_pow_right (by decide) (by unfold m;omega)).trans
      (Nat.pow_log_le_self 2 (by unfold H;positivity))
  have hu : H ≤ 2^(9*m+9) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold m;omega))
  have hj : A*t^entropyExp ≤ H^2 := by
    refine (Nat.mul_le_mul_right _ ha).trans_eq ?_
    change t*t^entropyExp = (t^wordExp)^2
    rw [← pow_succ',← pow_mul]
    congr 1
    unfold entropyExp wordExp
    omega
  refine ⟨m,by unfold m;omega,?_,hl,hu,?_⟩
  · refine hj.trans ((Nat.pow_le_pow_left hu 2).trans_eq ?_)
    rw [← pow_mul,show (9*m+9)*2=18*(m+1) by ring]
  have hr : A*t^entropyExp ≤ 2^(2*wordExp*t) := by
    refine hj.trans ?_
    unfold H
    rw [show 2*wordExp*t=t*wordExp*2 by ring,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
  have hm := Nat.log_mono_right (b:=2) hr
  rw [Nat.log_pow (by decide : 1 < 2)] at hm
  have h₁ : t ≤ t^labelExp := Nat.le_self_pow (by have := label_lower;omega) t
  rw [horizon,add_mul,one_mul]
  exact Nat.add_le_add (hm.trans (Nat.mul_le_mul_left _ h₁)) (by omega)

#print axioms parameters

end Cyclic.Orders.Joint.Tall
end
