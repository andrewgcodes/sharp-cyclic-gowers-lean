import OrdersPackApply

/-! Quantifiers for the full finite packet, starting with
fifth-norm mass. The ordinary scale precedes both the signed
word horizons and the fine cutoff. -/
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
theorem fifth_packets (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B D : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧ 1 ≤ D ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    let e := Plan.totalCost B U v
    let m := Plan.limit D U e
    ∀ w q W : ℕ, 27*(3*N)+4 ≤ W → w+4 ≤ W →
    ∀ H : ℕ, 3+w+e+q ≤ H → ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T →
    ∃ G n : ℕ, 1 ≤ G ∧
    let r := (W+2*C+7)*C
    let g := horizon T (room C W H (draws b))
    let price := fun j : ℕ => Plan.size₀ r m q w e T j
    ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.accepts (e*t^b) (m*t^b) (w*t^b) (q*t^b)
          (fun j => (Return.Anchored.constant J K g G+12*(price j)^2*price j)*t^(3*b+2)) := by
  obtain ⟨C,L,K,U,B,hC,hL,hK,hU,hB,h⟩ := fifth_activated b hb A ha
  obtain ⟨D,hD,h₀⟩ := Plan.new_chart
  refine ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,?_⟩
  intro v hv P N e m w q W hW hw H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv W hW H
  refine ⟨J,hJ,?_⟩
  intro T hT
  obtain ⟨G,n,hG,h₂⟩ := h₁ T hT
  obtain ⟨n',hn'⟩ := threshold_both b hb J G
  obtain ⟨n'',hn''⟩ := Return.Anchored.rank_small W C b hb
  refine ⟨G,max n (max n' n''),hG,?_⟩
  intro r g price t ht hn
  have hh := ht.trans (Nat.le_self_pow (Nat.ne_of_gt hb) _)
  obtain ⟨M,hM⟩ := h₂ t ht (le_of_max_le_left hn)
  obtain ⟨R,hR⟩ := h₀ ((U+(U+63*e)+6*e)*t^b)
    (hh.trans (Nat.le_mul_of_pos_left _ (by omega)))
  refine ⟨max M (max R (2^(e*t^b)+1)),?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he,Z,Y,l,hl,Q,hQ⟩ := hM (le_of_max_le_left hp) hf hu
  refine ⟨E,ξ,he,Z,Y,l,hl,Q,?_,?_⟩
  · have hh' := Nat.mul_le_mul_right (t^b) hw
    rw [add_mul] at hh'
    apply le_trans _ (Nat.pow_le_pow_right (by decide) (show w*t^b+4 ≤ W*t^b by omega))
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  obtain ⟨T₀,⟨M₀⟩⟩ := Q.tables hQ ((2^(e*t^b))^7) le_rfl
  obtain ⟨hu₀,hc,hj⟩ := Plan.budget₀ (t:=t) (b:=b) U e
  obtain ⟨d,X,h₃⟩ := hR (le_of_max_le_left (le_of_max_le_right hp)) M₀ _ hu₀ hc hj
  have hEq : D*((U+(U+63*e)+6*e)*t^b) = m*t^b := (mul_assoc ..).symm
  rw [hEq] at h₃
  refine ⟨T₀,M₀,d,X,?_⟩
  intro K' C' hk hC' hn₀
  obtain ⟨F₀⟩ := h₃ K' C' hk hC' hn₀
  refine ⟨F₀,?_⟩
  intro j _ hc'
  obtain ⟨hT',hG'⟩ := hn' t (by omega)
  have hd := hn'' t (by omega)
  rw [mul_assoc] at hd
  obtain ⟨hE,h₄,h₅,h₆,h₇,h₈⟩ := Plan.scale₀ r m q w e T j (show 1 ≤ t^b by omega)
  rw [show r*t^(b+1) = (W+2*C+7)*(C*t^(b+1)) by unfold r;rw [mul_assoc]] at h₄
  have hs := (Scale.room_le C W H (draws b) (show 1 ≤ t^b by omega)).2.2
  obtain ⟨ht₁,_,ht₂⟩ := Scale.fits_clock T (room C W H (draws b)) (show 1 ≤ t^b by omega)
  have hb₁ := Nat.mul_le_mul_right (t^b) hH
  simp only [add_mul] at hb₁
  have hpa : 2^(e*t^b) < p := le_of_max_le_right (le_of_max_le_right hp)
  have hga : t^b+t^b+(w*t^b+e*t^b)+1 ≤ room C W H (draws b)*t^b := by omega
  exact Plan.Packet.bounded F₀ ht (G₀:=g) le_rfl rfl Z.common
    (by omega) (by omega) ht₂ hT' (Z.common.trans hG') hpa hd
    hga hc' hE h₄ h₅ h₆ h₇ h₈

#print axioms fifth_packets
end Cyclic.Orders.Joint.Response
end
