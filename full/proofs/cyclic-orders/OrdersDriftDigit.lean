import OrdersOrientedBridge

/-! Line digits are fixed before choosing two supports. Their
sum type has at most the sum of the private visible ranks plus
one constant position per replica. -/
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

variable {p k n b : ℕ} [Fact (Nat.Prime p)]

def digit {s : ℕ} (Z : ZMod p → Vec s) (v : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (i : Option (Fin s)) : ℤ := ⌊eval (shifted Z v ∘ x) w i⌋

lemma digit_spec {s : ℕ} {Z : ZMod p → Vec s} (hz : Lifts n Z)
    (v : ZMod p) (x : Ends p) (w : Ten → ℤ)
    (hw : cost w ≤ 2^b) (h0 : ∑ j, w j = 0) (ht : eval x w = 0) (i : Option (Fin s)) :
    (digit Z v x w i).natAbs ≤ 2^(b+n) ∧
      eval (shifted Z v ∘ x) w i = (digit Z v x w i : ℝ) := by
  obtain ⟨z,hb,hv⟩ := Menu.int_vector (Menu.shifted_digits hz v x w h0 ht)
    (Menu.eval_bounded (fun j _ => Menu.shifted_bound hz v (x j)) hw)
  rw [digit,← hv,Int.floor_intCast]
  exact ⟨hb i,rfl⟩

theorem digit_count (r : Fin k → ℕ) (hr : ∀ i, r i ≤ n) :
    Fintype.card (Σ i, Option (Fin (r i))) ≤ k*(n+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_option,Fintype.card_fin]
  apply (sum_le_sum (s:=univ) (fun i _ => Nat.succ_le_succ (hr i))).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

#print axioms digit_spec
#print axioms digit_count
end Cyclic.Orders.Joint.Response
end
