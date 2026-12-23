import OrdersPlaneReady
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

set_option maxHeartbeats 4000000 in
theorem fifth_identity (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧
    ∀ v P N W : ℕ, 64*K+21 ≤ v → v+2*U+12 ≤ P → 12307*P+2*U+12 ≤ N →
    27*N+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*N ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∀ s : ℕ, 2*(12307*(N*t^b)+4*(U*t^b))+3 ≤ s →
    let i := Plan.cost₁ (N*t^b) (U*t^b) s
    let b₁ := B*(i+1)
    let b₂ := B*(Joint.Scale.remaining i b₁+1)
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∀ l : ℕ, Plan.gapBits (P*t^b) (N*t^b) (t^b) (U*t^b) s b₁ b₂ ≤ l →
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Ready s b₁ b₂ := by
  obtain ⟨C,L,K,U,hC,hL,hK,hU,h⟩ := fifth_planes b hb A ha
  obtain ⟨B,hB,h₀⟩ := Plan.precompute
  refine ⟨C,L,K,U,B,hC,hL,hK,hU,hB,?_⟩
  intro v P N W hv hP hN hw H
  obtain ⟨J,hJ,h₁⟩ := h v P N W hv hP hN hw H
  refine ⟨J,hJ,?_⟩
  intro T hT
  obtain ⟨G,n,hG,h₂⟩ := h₁ T hT
  obtain ⟨n',hn'⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small ((W+2*C+7)*C) (b+1))
  refine ⟨G,max n n',hG,?_⟩
  intro t ht hn s hs i b₁ b₂
  have hi : 1 ≤ i := by unfold i Plan.cost₁ Joint.Scale.paired;omega
  obtain ⟨R,hR⟩ := h₀ i hi
  obtain ⟨M,hM⟩ := h₂ t ht (le_of_max_le_left hn)
  refine ⟨max R M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he,Z,Y,hY⟩ := hM (le_of_max_le_right hp) hf hu
  refine ⟨E,ξ,he,Z,Y,?_⟩
  intro l hl
  obtain ⟨Q⟩ := hY (2^l) (pow_le_pow_right₀ (by norm_num) (by unfold Plan.gapBits at hl;omega))
  have hm := hn' t (le_of_max_le_right hn)
  rw [mul_assoc] at hm
  have hh := hR (p:=p) (le_of_max_le_left hp)
  exact ⟨Q,Q.ready (hm.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_self_pow (Nat.ne_of_gt hb) t).trans (Nat.le_mul_of_pos_left _ hU))))
    hs hl hh.1 hh.2⟩

#print axioms fifth_identity
end Cyclic.Orders.Joint.Response
end
