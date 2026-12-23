import OrdersArbitraryWord

/-! The mixed real response on a popular subset of the given domain. No frequency or common signal is needed. -/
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


set_option maxHeartbeats 7400000 in
theorem arbitrary_pairs (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧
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
    let v₀ := Plan.Packet.Rate.totalDensity A₀ e m
    let w₀ := Plan.Packet.Rate.totalError A₀ e m 1 T₀
    ∀ J' ≥ Plan.Packet.Rate.threshold A₀ e m 1 T₀,
    ∀ s₀ ≥ Gain.allowance m c r R e J' v₀ w₀,
    ∃ K₁ n : ℕ, 1 ≤ K₁ ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.WithPairs (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (J'*t^b) (K₁*t^b) (w₀*t^b)
          (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) (K₁*t^(b+1)) := by
  obtain ⟨C₀,hC₀,C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := arbitrary_word b hb A ha
  refine ⟨C₀,hC₀,C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP hK₀ w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R v₀ w₀ J' hJ' s₀ hs
  obtain ⟨n,hn⟩ := h₂ c hc hc' J' hJ' s₀ hs
  let A₁ := C₀*s₀+s₀+8*v₀+3
  obtain ⟨K₁,N₁,hK₁,hh⟩ := Plan.companions_at b A₁ w₀ (m*(2*R)) (by omega) (by unfold A₁;omega)
  refine ⟨K₁,max n N₁,hK₁,?_⟩
  intro t ht hnt
  obtain ⟨M,hM⟩ := hn t ht (le_of_max_le_left hnt)
  obtain ⟨M',hM'⟩ := hh t (le_of_max_le_right hnt)
  refine ⟨max M M',?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM (le_of_max_le_left hp) hf hu
  have hd := pair_density C₀ s₀ t b v₀ (by omega)
  have hpair : Plan.PairAt p (C₀*(s₀*t^b)+s₀*t^b+(8*(v₀*t^b)+3)) (w₀*t^b)
      (K₁*t^(b+1)) (K₁*t^b) (m*(2*R)*t^(3*b+2)) :=
    hM' (le_of_max_le_right hp) hd le_rfl
  exact ⟨Z,Y,l,hl,Q,hQ.attach hpair le_rfl⟩

#print axioms arbitrary_pairs

set_option maxHeartbeats 7400000 in
theorem arbitrary_readout (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧
    ∃ C L K U B D A₀ : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ K ∧ 1 ≤ U ∧ 1 ≤ B ∧ 1 ≤ D ∧ 1 ≤ A₀ ∧
    ∀ v : ℕ, 64*K+21 ≤ v →
    let P := v+2*U+12
    let N := top B U v
    let e := Plan.totalCost B U v
    let m := Plan.limit D U e
    ∀ T₀ : ℕ, 1 ≤ T₀ → Plan.Packet.third e m ≤ T₀ →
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
    let v₀ := Plan.Packet.Rate.totalDensity A₀ e m
    let w₀ := Plan.Packet.Rate.totalError A₀ e m 1 T₀
    ∀ J' ≥ Plan.Packet.Rate.threshold A₀ e m 1 T₀,
    ∀ s₀ ≥ Gain.allowance m c r R e J' v₀ w₀,
    ∃ K₁ n : ℕ, 1 ≤ K₁ ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.WithReadout (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (J'*t^b) (K₁*t^b) (w₀*t^b)
          (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) (K₁*t^(b+1)) := by
  obtain ⟨C₀,hC₀,C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := arbitrary_pairs b hb A ha
  refine ⟨C₀,hC₀,C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hh hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP hK₀ w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R v₀ w₀ J' hJ' s₀ hs
  obtain ⟨K₁,n,hK₁,hn⟩ := h₂ c hc hc' J' hJ' s₀ hs
  refine ⟨K₁,n,hK₁,?_⟩
  intro t ht hnt
  obtain ⟨M,hM⟩ := hn t ht hnt
  refine ⟨M,?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  refine ⟨Z,Y,l,hl,Q,hQ.readout (Nat.mul_pos hh (by positivity)) ?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

#print axioms arbitrary_readout

set_option maxHeartbeats 7800000 in
theorem arbitrary_fixed (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C₀ C L W T H G J K U v P N e m w T₀ c R J' w₀ s₀ : ℕ,
    ∃ K₁ n : ℕ, 1 ≤ K₁ ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        Dreal Freal,
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ e*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.WithReadout (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (J'*t^b) (K₁*t^b) (w₀*t^b)
          (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) (K₁*t^(b+1)) := by
  obtain ⟨C₀,_,C,L,K,U,B,D,A₀,_,_,_,_,_,_,_,h⟩ := arbitrary_readout b hb A ha
  let v := 64*K+21
  let P := v+2*U+12
  let N := top B U v
  let e := Plan.totalCost B U v
  let m := Plan.limit D U e
  let T₀ := 1+Plan.Packet.third e m+Plan.Packet.Rate.totalBase A₀ e m
  let w := 27*T₀+4
  let W := (27*(3*N)+4)+(w+4)
  let H := 3+w+e+320
  obtain ⟨J,_,h₁⟩ := h v le_rfl T₀ (by unfold T₀;omega)
    (by change Plan.Packet.third e m ≤ T₀;unfold T₀;omega)
    (by change Plan.Packet.Rate.totalBase A₀ e m ≤ T₀;unfold T₀;omega)
    w W le_rfl (Nat.le_add_right _ _) (Nat.le_add_left _ _) H le_rfl
  let T := 90*(3*N)+(90*T₀+1)
  obtain ⟨G,_,h₂⟩ := h₁ T (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  let r := (W+2*C+7)*C
  let g := horizon T (room C W H (draws b))
  let c := 7*T₀+Plan.Packet.Rate.totalCutoff A₀ e m
  let price := Plan.size₀ r m 320 w e T (9*c+1)
  let R := Return.Anchored.constant J K g G+12*price^2*price
  let v₀ := Plan.Packet.Rate.totalDensity A₀ e m
  let w₀ := Plan.Packet.Rate.totalError A₀ e m 1 T₀
  let J' := Plan.Packet.Rate.threshold A₀ e m 1 T₀
  let s₀ := Gain.allowance m c r R e J' v₀ w₀
  exact ⟨C₀,C,L,W,T,H,G,J,K,U,v,P,N,e,m,w,T₀,c,R,J',w₀,s₀,
    h₂ c (Nat.le_add_right _ _) (Nat.le_add_left _ _) J' le_rfl s₀ le_rfl⟩

#print axioms arbitrary_fixed

set_option maxHeartbeats 7500000 in
theorem arbitrary_sheet (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ L n : ℕ, 1 ≤ L ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {Dreal : Point (ZMod p) → Prop} {Freal : Point (ZMod p) → ℝ},
      eps (A*t^b) ≤ pr Dreal → Separate3 Dreal Freal →
      ∃ T : Point (ZMod p) → Prop, (∀ x, T x → Dreal x) ∧ eps (L*t^b) ≤ pr T ∧
      Separate3 T Freal ∧
      ∃ S : Sheet p, S.Bounded T (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) ∧
        S.Exact T Freal (L*t^b) := by
  obtain ⟨C₀,C,L₀,W,T,H,G,J,K,U,v,P,N,e,m,w,T₀,c,R,J',w₀,s₀,K₁,n,_,h⟩ :=
    arbitrary_fixed b hb A ha
  let L₁ := bitCharge b e m c K₁ w₀ s₀ R T₀ J'
  let r := (W+2*C+7)*C + K₁
  let L := 1+L₁+r+2*R+Gain.rank C₀ s₀+K₁
  refine ⟨L,n,by unfold L;omega,?_⟩
  intro t ht hnt
  obtain ⟨M,hM⟩ := h t ht hnt
  refine ⟨M,?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,_,Q,hQ⟩ := hM hp hf hu
  obtain ⟨hd,hr⟩ := log_charge hb ht m R
  obtain ⟨_,h₁,h₂⟩ := bit_charge (b:=b) ht e m c K₁ w₀ s₀ R T₀ J'
  obtain ⟨T',hT,hp',hs,S,hS,hF⟩ := hQ.expose hd hr h₁ h₂
  have hl : L₁*t^b ≤ L*t^b := Nat.mul_le_mul_right _ (by unfold L;omega)
  refine ⟨T',hT,le_trans ?_ hp',hs,S,hS.mono hl ?_ ?_ ?_,hF.mono hl⟩
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by unfold L;omega)))
  · rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold L r;omega)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold L;omega)
  · exact Nat.mul_le_mul_right _ (by unfold L;omega)

#print axioms arbitrary_sheet

end Cyclic.Orders.Joint.Response
end
