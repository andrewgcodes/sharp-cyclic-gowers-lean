import OrdersReturnTwoBox

/-! The scalar count now reduces to the single estimate
on three-variable ordered chains. The starting threshold may be
enlarged after all lower-arity estimates are fixed. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


theorem monotone {c : ℕ} (h : Spread.Compact r N c) (hs : N ≤ s) : Spread.Compact r s c := by
  intro n l d e hn
  exact h (hs.trans hn)

theorem of_three {c : ℕ} (hc : 1 ≤ c) (h : Spread.Compact 3 N c) :
    ∃ C N' : ℕ, ∀ n ≥ N', Gain.Tables C n := by
  obtain ⟨N₂,C₂,hC₂,h₂⟩ := compact_two
  obtain ⟨C,hC⟩ := Walks.compact_remaining (N:=max N₂ N)
    ⟨C₂,hC₂,monotone h₂ (le_max_left _ _)⟩ ⟨c,hc,monotone h (le_max_right _ _)⟩
  exact ⟨C,_,hC⟩

#print axioms of_three
end Cyclic.Orders.Joint.ReturnTwo
end
