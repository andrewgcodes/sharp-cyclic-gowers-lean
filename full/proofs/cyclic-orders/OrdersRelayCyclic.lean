import OrdersRelayInverse

/-! A common integer array and one multiplier for
an arbitrary number of coordinates. All original error coordinates
are restored on their own scalar progression. -/
noncomputable section
namespace Cyclic.Orders.Joint.Relay
open Finset
open Denom.Exact (IBox ev)
open NearFour (Vec Regular)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Three (Small)
open Menu (eval)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n b d e r l m k t : ℕ} [NeZero m] {W : Vec d}


theorem cyclic :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m d e r : ℕ} [NeZero m], 2 ≤ n → e ≤ n →
      m ≤ 2^(n^2+1) → r*d ≤ 2^(48*n) →
      ∀ {W : Vec d} {f : ZMod m → Vec r},
      Palette n (boxes r e W) f → Description (C*n) W f := by
  obtain ⟨C,hC,h⟩ := Digits.cyclic
  refine ⟨C,hC,?_⟩
  intro n m d e r _ hn he hm hd W f hf
  obtain ⟨a,b,hb⟩ := Response.scalarize (Sum.elim f (data r W))
  have hd' : Fintype.card (Sides r d) ≤ 2^(48*n) := by
    simpa only [Sides,Fintype.card_prod,Fintype.card_fin] using hd
  apply restore (a:=a) (b₀:=b) (fun i => hb (Sum.inr i)) (fun x => hb (Sum.inl x))
  exact h hn he hm hd' (push_palette a hf)

#print axioms cyclic
end Cyclic.Orders.Joint.Relay
end
