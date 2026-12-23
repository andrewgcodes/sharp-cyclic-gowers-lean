import OrdersCommonClocks

/-! The two references per coordinate are chosen on the final
domain after the six clock pools. The chart and density constants
precede the two word horizons and the recurrence threshold. -/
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

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

open Scale (room horizon)
open Gowers
open Gowers.Glue (unit)

set_option maxHeartbeats 1800000 in
theorem fifth_anchors (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧
    ∀ W H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, ∃ G N : ℕ, 1 ≤ G ∧
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
        Nonempty (Z.Anchored (T*t^b) (room C W H (draws b)) J K t b) := by
  obtain ⟨C,L,hC,hL,H₀⟩ := fifth_return b hb A ha
  obtain ⟨K,hK,H₁⟩ := anchor b hb C L
  refine ⟨C,L,K,hC,hL,hK,fun W H => ?_⟩
  obtain ⟨J,N,hJ,H₂⟩ := H₁ W H
  refine ⟨J,hJ,fun T => ?_⟩
  obtain ⟨G,N',hG,H₃⟩ := H₀ W (horizon T (room C W H (draws b)))
  refine ⟨G,max N N',hG,fun t ht hN => ?_⟩
  obtain ⟨M,hM⟩ := H₃ t ht (le_of_max_le_right hN)
  refine ⟨max M (max ((2^(t^b))^2+1) (max (2^(T*t^b+1)) (2^(probeCost K t b+1)))),?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he,⟨Z⟩⟩ := hM (le_of_max_le_left hp) hf hu
  exact ⟨E,ξ,he,Z,H₂ t ht (le_of_max_le_left hN) T (by omega) (by omega) (by omega) Z⟩

#print axioms fifth_anchors
end Cyclic.Orders.Joint.Response
end
