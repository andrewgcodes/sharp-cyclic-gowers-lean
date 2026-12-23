import OrdersArbitraryPlanes

/-! Use the actual separate Freiman equalities supplied on the graph when peeling the three slopes. -/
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
theorem arbitrary_packets (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.accepts (e*t^b) (m*t^b) (w*t^b) (q*t^b)
          (fun j => (Return.Anchored.constant J K g G+12*(price j)^2*price j)*t^(3*b+2)) := by
  obtain ⟨C,L,K,U,B,hC,hL,hK,hU,hB,h⟩ := arbitrary_activated b hb A ha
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
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM (le_of_max_le_left hp) hf hu
  refine ⟨Z,Y,l,hl,Q,?_,?_⟩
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

#print axioms arbitrary_packets

set_option maxHeartbeats 5000000 in
theorem arbitrary_integral (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.recovered (e*t^b) (m*t^b) (w*t^b) j₀ (R*t^(2*b+2)) := by
  obtain ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,h⟩ :=
    arbitrary_packets b (by omega) A ha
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
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  refine ⟨Z,Y,l,hl,Q,?_⟩
  have hh := h₃ t (le_of_max_le_right hn)
  rw [show r*t^(b+1) = (W+2*C+7)*(C*t^(b+1)) by unfold r;rw [mul_assoc]] at hh
  exact Plan.recover hj hh hQ

#print axioms arbitrary_integral

set_option maxHeartbeats 5000000 in
theorem arbitrary_slopes (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B D : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧ 1 ≤ D ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    let e := Plan.totalCost B U v
    let m := Plan.limit D U e
    ∀ T₀ : ℕ, Plan.Packet.third e m ≤ T₀ →
    ∀ w W : ℕ, 27*T₀+4 ≤ w → 27*(3*N)+4 ≤ W → w+4 ≤ W →
    ∀ H : ℕ, 3+w+e+320 ≤ H → ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T → 90*T₀+1 ≤ T →
    ∃ G : ℕ, 1 ≤ G ∧
    let r := (W+2*C+7)*C
    let g := horizon T (room C W H (draws b))
    ∀ c : ℕ, 7*T₀ ≤ c →
    let j₀ := 9*c+1
    let price := Plan.size₀ r m 320 w e T j₀
    let R := Return.Anchored.constant J K g G+12*price^2*price
    ∃ n : ℕ, ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Prepared (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2)) := by
  obtain ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,h⟩ := arbitrary_integral b hb A ha
  refine ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,?_⟩
  intro v hv P N e m T₀ hP w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv w W hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT
  refine ⟨G,hG,?_⟩
  intro r g c hc j₀ price R
  obtain ⟨n,h₃⟩ := h₂ j₀ (by unfold j₀;omega)
  refine ⟨n,?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₃ t ht hn
  refine ⟨M,?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  refine ⟨Z,Y,l,hl,Q,?_⟩
  have h₄ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have h₅ := Nat.mul_le_mul_right (t^b) hw
  have h₆ := Nat.mul_le_mul_right (t^b) hT'
  have h₇ := Nat.mul_le_mul_right (t^b) hc
  have h₈ := Nat.mul_le_mul_right (t^b) (show 9*c ≤ j₀ by unfold j₀;omega)
  simp only [add_mul,mul_assoc,one_mul] at h₅ h₆ h₇ h₈
  exact Plan.prepare hQ ((Plan.Packet.scale_third _ _ _ h₄).trans
    (Nat.mul_le_mul_right _ hP)) (by omega) (by omega) h₇ h₈

#print axioms arbitrary_slopes

set_option maxHeartbeats 7400000 in
theorem arbitrary_removed (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L K U B D A₀ : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧ 1 ≤ D ∧ 1 ≤ A₀ ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    let e := Plan.totalCost B U v
    let m := Plan.limit D U e
    ∀ T₀ : ℕ, Plan.Packet.third e m ≤ T₀ →
    Plan.Packet.Rate.totalBase A₀ e m ≤ T₀ →
    ∀ w W : ℕ, 27*T₀+4 ≤ w → 27*(3*N)+4 ≤ W → w+4 ≤ W →
    ∀ H : ℕ, 3+w+e+320 ≤ H → ∃ J : ℕ, 1 ≤ J ∧ ∀ T : ℕ, 90*(3*N) ≤ T → 90*T₀+1 ≤ T →
    ∃ G : ℕ, 1 ≤ G ∧
    let r := (W+2*C+7)*C
    let g := horizon T (room C W H (draws b))
    ∀ c : ℕ, 7*T₀ ≤ c → Plan.Packet.Rate.totalCutoff A₀ e m ≤ c →
    let j₀ := 9*c+1
    let price := Plan.size₀ r m 320 w e T j₀
    let R := Return.Anchored.constant J K g G+12*price^2*price
    ∃ n : ℕ, ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Peeled (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (Plan.Packet.Rate.threshold A₀ e m 1 T₀*t^b) (Plan.Packet.Rate.totalDensity A₀ e m*t^b)
          (Plan.Packet.Rate.totalError A₀ e m 1 T₀*t^b) := by
  obtain ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,h⟩ := arbitrary_slopes b hb A ha
  obtain ⟨A₀,hA₀,hValid⟩ := Plan.Packet.Rate.valid
  refine ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R
  obtain ⟨n,h₃⟩ := h₂ c hc
  obtain ⟨n',hr⟩ := Plan.Packet.Rate.threshold_rank b e m R (by omega)
  refine ⟨max n n',?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₃ t ht (le_of_max_le_left hn)
  obtain ⟨M',hM'⟩ := Plan.Packet.Rate.prime_all hValid
    (Plan.Packet.Rate.initialMass (e*t^b) (m*t^b)) (m*t^b)
  refine ⟨max M M',?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM (le_of_max_le_left hp) hf hu
  refine ⟨Z,Y,l,hl,Q,?_⟩
  have ht' : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have hw' : 3 ≤ w*t^b := (show 3 ≤ w by omega).trans (Nat.le_mul_of_pos_right _ ht')
  exact Plan.peeled hQ hu ht' hw' (hr t (le_of_max_le_right hn))
    hK₀ hc hc' (hM' (le_of_max_le_right hp))

#print axioms arbitrary_removed

end Cyclic.Orders.Joint.Response
end
