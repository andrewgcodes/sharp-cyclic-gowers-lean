import OrdersPlaneBudget

/-! From the actual fifth norm, at sufficiently large primes,
to the two simultaneous slope laws for every measured table.
The period gap and fine cutoff may be prescribed last. -/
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

set_option maxHeartbeats 3000000 in
theorem fifth_planes (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧
    ∀ v P N W : ℕ, 64*K+21 ≤ v → v+2*U+12 ≤ P → 12307*P+2*U+12 ≤ N →
    27*N+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*N ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∀ R : ℝ, 2^(3025*(N*t^b)+8*t^b+7) ≤ R →
        Nonempty (Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) R) := by
  obtain ⟨C,L,K,hC,hL,hK,h⟩ := fifth_anchors b hb A ha
  obtain ⟨u,hu,hs⟩ := Return.Anchored.simultaneous_charts
  let U := u*Budget.stack C L K
  refine ⟨C,L,K,U,hC,hL,hK,Nat.mul_pos hu (Budget.stack_pos ..),?_⟩
  intro v P N W hv hP hN hw H
  obtain ⟨J,hJ,h₁⟩ := h W H
  refine ⟨J,hJ,?_⟩
  intro T hT
  obtain ⟨G,n,hG,h₂⟩ := h₁ T
  obtain ⟨n',hn'⟩ := Budget.rank b hb C (W+2*C)
  refine ⟨G,max n n',hG,?_⟩
  intro t ht hn
  have hh := ht.trans (Nat.le_self_pow (Nat.ne_of_gt hb) t)
  have hS := Budget.stack_pos C L K
  obtain ⟨M,hM⟩ := h₂ t ht (le_of_max_le_left hn)
  obtain ⟨R,hR⟩ := hs (Budget.stack C L K*t^b) (hh.trans (Nat.le_mul_of_pos_left _ hS))
  refine ⟨max M R,?_⟩
  intro p _ hp f hf hU
  obtain ⟨E,ξ,he,Z,⟨Y⟩⟩ := hM (le_of_max_le_left hp) hf hU
  refine ⟨E,ξ,he,Z,Y,?_⟩
  intro L' hL'
  obtain ⟨d,X,hx,hx',h₀⟩ := hR (le_of_max_le_right hp) Y
    (Budget.stack_le Z (by omega))
  rw [← mul_assoc] at hx hx'
  let A₀ : Y.Visible (U*t^b) := ⟨d,X,hx,hx',h₀⟩
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := Budget.costs hh hP hN hw hT (le_refl (W+2*C))
  exact Y.prepare A₀ hh e₅ (hn' t (le_of_max_le_right hn))
    ((Scale.probe_rate K ht b).trans (Nat.mul_le_mul_right _ hv)) e₁ e₂
    (by rw [Z.words];exact e₃) e₄ hL'

#print axioms fifth_planes
end Cyclic.Orders.Joint.Response
end
