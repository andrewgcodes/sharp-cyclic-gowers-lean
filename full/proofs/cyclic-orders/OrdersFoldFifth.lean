import OrdersFoldComplete

/-! From fifth uniformity to exact recovery of all measured
and formal packet values. The cutoff exponent can be chosen
after the ordinary budget, before setting the large threshold. -/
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
theorem fifth_integral (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B D : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧ 1 ≤ D ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    let e := Plan.totalCost B U v
    let m := Plan.limit D U e
    ∀ w W : ℕ, 27*(3*N)+4 ≤ W → w+4 ≤ W →
    ∀ H : ℕ, 3+w+e+320 ≤ H → ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T →
    ∃ G : ℕ, 1 ≤ G ∧
    let r := (W+2*C+7)*C
    let g := horizon T (room C W H (draws b))
    ∀ j₀ : ℕ, 1 ≤ j₀ →
    let price := Plan.size₀ r m 320 w e T j₀
    let R := Return.Anchored.constant J K g G+12*price^2*price
    ∃ n : ℕ, ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.recovered (e*t^b) (m*t^b) (w*t^b) j₀ (R*t^(2*b+2)) := by
  obtain ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,h⟩ :=
    fifth_packets b (by omega) A ha
  refine ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,?_⟩
  intro v hv P N e m w W hW hw H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv w 320 W hW hw H hH
  refine ⟨J,hJ,?_⟩
  intro T hT
  obtain ⟨G,n,hG,h₂⟩ := h₁ T hT
  refine ⟨G,hG,?_⟩
  intro r g j₀ hj price R
  obtain ⟨n',h₃⟩ := Plan.admissible b r R hb
  refine ⟨max n n',?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₂ t ht (le_of_max_le_left hn)
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,hE,Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  refine ⟨E,ξ,hE,Z,Y,l,hl,Q,?_⟩
  have hh := h₃ t (le_of_max_le_right hn)
  rw [show r*t^(b+1) = (W+2*C+7)*(C*t^(b+1)) by unfold r;rw [mul_assoc]] at hh
  exact Plan.recover hj hh hQ

#print axioms fifth_integral
end Cyclic.Orders.Joint.Response
end
