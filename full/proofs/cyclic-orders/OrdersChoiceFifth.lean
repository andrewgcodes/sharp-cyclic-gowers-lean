import OrdersChoice

/-! Specialization to the actual heavy spectrum, with the same
graph retained through all declarations of the response data. -/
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

open Gowers
open Gowers.Glue (unit)

set_option maxHeartbeats 800000 in
theorem fifth_return (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ ∀ W G : ℕ, ∃ K N : ℕ, 1 ≤ K ∧
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      Nonempty (Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (G*t^b) (draws b) (K*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p)) := by
  have hA : 1 ≤ Spectrum.cost 2 * A := Nat.mul_pos (by unfold Spectrum.cost; positivity) ha
  obtain ⟨C,L,hC,hL,H⟩ := first_return (V:=ℝ) b hb _ hA
  refine ⟨C,L,hC,hL,fun W G => ?_⟩
  obtain ⟨K,N,hK,H'⟩ := H W G
  refine ⟨K,N,hK,fun t ht hN => ?_⟩
  obtain ⟨M,hM⟩ := H' t ht hN
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,h⟩ := triple (Nat.mul_pos ha (Nat.one_le_pow _ _ (by omega))) hf hu
  obtain ⟨hd,hs⟩ := source h
  rw [← Nat.mul_assoc] at hd
  exact ⟨E,ξ,h,hM hp hd hs⟩

#print axioms fifth_return
end Cyclic.Orders.Joint.Response
end
