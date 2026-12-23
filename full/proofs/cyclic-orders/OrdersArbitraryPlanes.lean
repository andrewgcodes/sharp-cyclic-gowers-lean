import OrdersTensorFifth

/-! Build the ordinary measurements on a prescribed dense scalar triple graph. All thresholds precede the choice of the graph. -/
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


set_option maxHeartbeats 1800000 in
theorem arbitrary_anchors (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧
    ∀ W H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, ∃ G N : ℕ, 1 ≤ G ∧
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
        Nonempty (Z.Anchored (T*t^b) (room C W H (draws b)) J K t b) := by
  obtain ⟨C,L,hC,hL,H₀⟩ := first_return (V:=ℝ) b hb A ha
  obtain ⟨K,hK,H₁⟩ := anchor b hb C L
  refine ⟨C,L,K,hC,hL,hK,fun W H => ?_⟩
  obtain ⟨J,N,hJ,H₂⟩ := H₁ W H
  refine ⟨J,hJ,fun T => ?_⟩
  obtain ⟨G,N',hG,H₃⟩ := H₀ W (horizon T (room C W H (draws b)))
  refine ⟨G,max N N',hG,fun t ht hN => ?_⟩
  obtain ⟨M,hM⟩ := H₃ t ht (le_of_max_le_right hN)
  refine ⟨max M (max ((2^(t^b))^2+1) (max (2^(T*t^b+1)) (2^(probeCost K t b+1)))),?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z⟩ := hM (le_of_max_le_left hp) hf hu
  exact ⟨Z,H₂ t ht (le_of_max_le_left hN) T (by omega) (by omega) (by omega) Z⟩

#print axioms arbitrary_anchors

set_option maxHeartbeats 3000000 in
theorem arbitrary_planes (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧
    ∀ v P N W : ℕ, 64*K+21 ≤ v → v+2*U+12 ≤ P → 12307*P+2*U+12 ≤ N →
    27*N+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*N ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∀ R : ℝ, 2^(3025*(N*t^b)+8*t^b+7) ≤ R →
        Nonempty (Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) R) := by
  obtain ⟨C,L,K,hC,hL,hK,h⟩ := arbitrary_anchors b hb A ha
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
  intro p _ hp Dreal Freal hf hU
  obtain ⟨Z,⟨Y⟩⟩ := hM (le_of_max_le_left hp) hf hU
  refine ⟨Z,Y,?_⟩
  intro L' hL'
  obtain ⟨d,X,hx,hx',h₀⟩ := hR (le_of_max_le_right hp) Y
    (Budget.stack_le Z (by omega))
  rw [← mul_assoc] at hx hx'
  let A₀ : Y.Visible (U*t^b) := ⟨d,X,hx,hx',h₀⟩
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := Budget.costs hh hP hN hw hT (le_refl (W+2*C))
  exact Y.prepare A₀ hh e₅ (hn' t (le_of_max_le_right hn))
    ((Scale.probe_rate K ht b).trans (Nat.mul_le_mul_right _ hv)) e₁ e₂
    (by rw [Z.words];exact e₃) e₄ hL'

#print axioms arbitrary_planes

set_option maxHeartbeats 5000000 in
theorem arbitrary_shared (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    ∀ W : ℕ, 27*(3*N)+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, ∀ ht : 2 ≤ t, n ≤ t →
    let stages := Plan.sequence B U v (t^b) (Nat.one_le_pow _ _ (Nat.le_trans (by decide : 1 ≤ 2) ht))
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∀ l : ℕ, 3025*(N*t^b)+8*t^b+7+stages.bits ≤ l →
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Shared stages := by
  obtain ⟨C,L,K,U,hC,hL,hK,hU,h⟩ := arbitrary_planes b hb A ha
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
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,hY⟩ := hM (le_of_max_le_right hp) hf hu
  refine ⟨Z,Y,?_⟩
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

#print axioms arbitrary_shared

set_option maxHeartbeats 5000000 in
theorem arbitrary_activated (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    ∀ W : ℕ, 27*(3*N)+4 ≤ W → ∀ H : ℕ, ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Uniform (Plan.totalCost B U v*t^b) := by
  obtain ⟨C,L,K,U,B,hC,hL,hK,hU,hB,h⟩ := arbitrary_shared b hb A ha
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
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,hY⟩ := hM hp hf hu
  have hh : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  let R := Plan.sequence B U v (t^b) hh
  let l := Plan.extra N*t^b + R.bits
  obtain ⟨hgap,hcut,hl,hd,r₀,r₁,r₂,j₀,j₁,j₂⟩ := Plan.account B U v hh
  obtain ⟨Q,hQ⟩ := hY l hgap
  exact ⟨Z,Y,l,hl,Q,Q.uniform R hQ hcut hd r₀ r₁ r₂ j₀ j₁ j₂⟩

#print axioms arbitrary_activated

end Cyclic.Orders.Joint.Response
end
