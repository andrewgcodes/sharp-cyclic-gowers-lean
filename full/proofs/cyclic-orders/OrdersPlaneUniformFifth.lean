import OrdersPlaneUniform

/-! All three measured identities with one common bit bound.
The bound is linear in the original scale. It is fixed before
the historical test lengths or recurrence margin. -/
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

open Cyclic.Orders.Joint.Response.Scale (room horizon)
open Gowers
open Gowers.Glue (unit)
open Return.Anchored (Plan)
open Return.Anchored.Plan (top)

set_option maxHeartbeats 5000000 in
theorem fifth_activated (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    ∀ W : ℕ, 27*(3*N)+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Uniform (Plan.totalCost B U v*t^b) := by
  obtain ⟨C,L,K,U,B,hC,hL,hK,hU,hB,h⟩ := fifth_shared b hb A ha
  refine ⟨C,L,K,U,B,hC,hL,hK,hU,hB,?_⟩
  intro v hv P N W hw H
  obtain ⟨J,hJ,h₁⟩ := h v hv W hw H
  refine ⟨J,hJ,?_⟩
  intro T hT
  obtain ⟨G,n,hG,h₂⟩ := h₁ T hT
  refine ⟨G,n,hG,?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₂ t ht hn
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he,Z,Y,hY⟩ := hM hp hf hu
  have hh : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  let R := Plan.sequence B U v (t^b) hh
  let l := Plan.extra N*t^b + R.bits
  obtain ⟨hgap,hcut,hl,hd,r₀,r₁,r₂,j₀,j₁,j₂⟩ := Plan.account B U v hh
  obtain ⟨Q,hQ⟩ := hY l hgap
  exact ⟨E,ξ,he,Z,Y,l,hl,Q,Q.uniform R hQ hcut hd r₀ r₁ r₂ j₀ j₁ j₂⟩

#print axioms fifth_activated
end Cyclic.Orders.Joint.Response
end
