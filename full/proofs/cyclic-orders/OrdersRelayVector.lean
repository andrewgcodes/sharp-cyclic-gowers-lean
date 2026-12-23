import OrdersRelayMeasurement

/-! Uniform vector digit measurement with a single
multiplier and shared tags. The restriction on the rank is on the
temporary product needed for the finite scalar encoding. -/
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


open Ordered (Idx)

theorem vector :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m d e r : ℕ} [NeZero m], 2 ≤ n → e ≤ n →
      m ≤ 2^(n^2+1) → r*d ≤ 2^(48*n) →
      ∀ {W : Vec d} {f : ZMod m → Vec r}, Palette n (boxes r e W) f →
      JointRead (C*n) W f ∧
      ∃ (q : ℕ) (g : Idx (C*n) → Vec r) (u : ZMod m → Idx (C*n))
        (P : Vec (C*n*r)), 1 ≤ q ∧ q ≤ 2^(C*n) ∧
        ∀ x i, Wide.Pair P W (C*n) (C*n) ((q • f x - g (u x)) i) := by
  obtain ⟨C,hC,h⟩ := cyclic
  refine ⟨C,hC,?_⟩
  intro n m d e r _ hn he hm hd W f hf
  have hh := h hn he hm hd hf
  exact ⟨joint hh,separate hh⟩

#print axioms vector
end Cyclic.Orders.Joint.Relay
end
