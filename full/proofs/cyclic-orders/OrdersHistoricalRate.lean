import OrdersHistoricalFifth

/-! Ten written endpoints. Here N bounds the polynomial bit
budgets and M bounds the hidden ranks. The extra log cost of
a tag is linear in M at fixed N and fixed replica count. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {k n n' b r r' d d' m l j N M : ℕ}

lemma pair_rate (hN : 1 ≤ N) (hM : N ≤ M)
    (hk : k ≤ N) (hn : n ≤ N) (hb : b ≤ N)
    (hr : r ≤ N) (hd : d ≤ M) (hj : j ≤ 10) :
    starPrice (k+2) n b r d j ≤ N*(148*M) := by
  have h₁ := Nat.mul_le_mul (show k+2+n+1+2 ≤ 7*N by omega)
    (Nat.mul_le_mul hj (show r+1 ≤ 2*M by omega))
  have h₂ := Nat.mul_le_mul (show b+(k+2)+2*n+2 ≤ 8*N by omega) hd
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

theorem ticket_rate (hN : 1 ≤ N) (hM : N ≤ M)
    (hk : k ≤ N) (hn : n ≤ N) (hn' : n' ≤ N) (hb : b ≤ N)
    (hr : r ≤ N) (hr' : r' ≤ N) (hd : d ≤ M) (hd' : d' ≤ M)
    (hm : m ≤ N) (hj : j ≤ 10) (l : ℕ) :
    ticket (k+2) n b r d n' r' d' m l j ≤ N*((296+70*l)*M) := by
  have h₁ := pair_rate hN hM hk hn hb hr hd hj
  have h₂ := pair_rate hN hM hk hn' hb hr' hd' hj
  have h₃ := Nat.mul_le_mul_right l (Nat.mul_le_mul (show k+2+m+1+2 ≤ 7*N by omega)
    (Nat.mul_le_mul hj (hm.trans hM)))
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans_eq (by ring)

#print axioms ticket_rate
end Cyclic.Orders.Joint.Menu
end
