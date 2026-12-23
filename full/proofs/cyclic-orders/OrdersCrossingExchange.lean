import OrdersCrossingPermute

/-! Exchange the two leading directions in the pairing.
After the exchange the new pivot is first, so subsequent
choices of direction can be made by reordering the tail. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


def exchangeHeads (v : X p (r+2)) : X p (r+2) :=
  Fin.cons (Fin.tail v 0) (Fin.cons (v 0) (Fin.tail (Fin.tail v)))

omit [Fact (Nat.Prime p)] in
lemma exchange_cons (x y : ZMod p) (h : X p r) :
    exchangeHeads (Fin.cons x (Fin.cons y h)) = Fin.cons y (Fin.cons x h) := by
  simp only [exchangeHeads,Fin.tail_cons,Fin.cons_zero]

lemma exchange_score (V : X p (r+2) → ℂ) :
    (𝔼 v, avg f v * conj (V (exchangeHeads v))) = 𝔼 v, avg f v * conj (V v) := by
  rw [expect_cons,expect_cons]
  conv_lhs =>
    arg 2
    ext x
    rw [expect_cons]
  conv_rhs =>
    arg 2
    ext y
    rw [expect_cons]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => expect_congr rfl fun x _ => expect_congr rfl fun h _ => ?_
  rw [exchange_cons,two_directions,two_directions,switch_correlation]

def advance (σ : Equiv.Perm (Fin (r+1))) (V : X p (r+2) → ℂ) (v : X p (r+2)) :=
  V (exchangeHeads (orderTail σ v))

theorem advance_score (σ : Equiv.Perm (Fin (r+1))) (V : X p (r+2) → ℂ) :
    (𝔼 v, avg f v * conj (advance σ V v)) = 𝔼 v, avg f v * conj (V v) :=
  (order_tail_score f σ (fun v => V (exchangeHeads v))).trans (exchange_score f V)

#print axioms exchange_cons
#print axioms exchange_score
#print axioms advance_score

end Cyclic.Orders.Joint.Crossing
end
