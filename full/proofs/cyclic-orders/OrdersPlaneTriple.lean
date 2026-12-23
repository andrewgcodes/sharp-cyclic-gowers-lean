import OrdersPlaneShared

/-! The three measured identities on one genuine triple graph.
All quantifiers over the word and recurrence horizons are
placed after choosing the exponents of the ordinary returns. -/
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
theorem fifth_shared (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    ∀ W : ℕ, 27*(3*N)+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, ∀ ht : 2 ≤ t, n ≤ t →
    let stages := Plan.sequence B U v (t^b) (Nat.one_le_pow _ _ (Nat.le_trans (by decide : 1 ≤ 2) ht))
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∀ l : ℕ, 3025*(N*t^b)+8*t^b+7+stages.bits ≤ l →
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Shared stages := by
  obtain ⟨C,L,K,U,hC,hL,hK,hU,h⟩ := fifth_planes b hb A ha
  obtain ⟨B,hB,h₀⟩ := Plan.precompute
  refine ⟨C,L,K,U,B,hC,hL,hK,hU,hB,?_⟩
  intro v hv P N W hw H
  obtain ⟨J,hJ,h₁⟩ := h v P N W hv le_rfl (Plan.wide_enough B U v) (by omega) H
  refine ⟨J,hJ,?_⟩
  intro T hT
  obtain ⟨G,n,hG,h₂⟩ := h₁ T (by omega)
  obtain ⟨n',hn'⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small ((W+2*C+7)*C) (b+1))
  refine ⟨G,max n n',hG,?_⟩
  intro t ht hn stages
  have hh : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  obtain ⟨R,hR⟩ := Plan.threshold (B:=B) h₀ U v hh
  obtain ⟨M,hM⟩ := h₂ t ht (le_of_max_le_left hn)
  refine ⟨max R M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he,Z,Y,hY⟩ := hM (le_of_max_le_right hp) hf hu
  refine ⟨E,ξ,he,Z,Y,?_⟩
  intro l hl
  obtain ⟨Q⟩ := hY (2^l) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hm := hn' t (le_of_max_le_right hn)
  rw [mul_assoc] at hm
  have hr := hm.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_self_pow (Nat.ne_of_gt hb) t).trans (Nat.le_mul_of_pos_left _ hU)))
  have ha : stages.first.N+stages.second.N+stages.third.N ≤ 3*N*t^b := by
    obtain ⟨e₁,e₂,e₃,_⟩ := Plan.scale_inputs B U v hh
    change stages.first.N ≤ N*t^b at e₁
    change stages.second.N ≤ N*t^b at e₂
    change stages.third.N = N*t^b at e₃
    rw [mul_assoc]
    omega
  refine ⟨Q,Q.share stages hr (by omega) ((Scale.probe_rate K ht b).trans
    (Nat.mul_le_mul_right _ hv)) ?_ ?_ (hR (le_of_max_le_left hp))⟩
  · have h₃ := Nat.mul_le_mul_right (t^b) hw
    rw [add_mul,mul_assoc 27] at h₃
    rw [Z.words]
    omega
  have h₄ := Nat.mul_le_mul_right (t^b) hT
  rw [mul_assoc 90] at h₄
  omega

#print axioms fifth_shared
end Cyclic.Orders.Joint.Response
end
