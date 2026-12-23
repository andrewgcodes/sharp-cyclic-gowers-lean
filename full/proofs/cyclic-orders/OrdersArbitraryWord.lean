import OrdersArbitrarySlopes

/-! Keep the full coarse dictionary attached to the prescribed scalar values. -/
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
theorem arbitrary_coarse (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
        Q.Returned (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (Plan.Packet.Rate.threshold A₀ e m 1 T₀*t^b) (Plan.Packet.Rate.totalDensity A₀ e m*t^b)
          (Plan.Packet.Rate.totalError A₀ e m 1 T₀*t^b) := by
  obtain ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := arbitrary_removed b hb A ha
  refine ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP hK₀ w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R
  obtain ⟨n,h₃⟩ := h₂ c hc hc'
  refine ⟨n,?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₃ t ht hn
  refine ⟨M,?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  exact ⟨Z,Y,l,hl,Q,hQ.returned⟩

#print axioms arbitrary_coarse

set_option maxHeartbeats 7400000 in
theorem arbitrary_words (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
        Q.Written (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (Plan.Packet.Rate.threshold A₀ e m 1 T₀*t^b) (Plan.Packet.Rate.totalDensity A₀ e m*t^b)
          (Plan.Packet.Rate.totalError A₀ e m 1 T₀*t^b) := by
  obtain ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := arbitrary_coarse b hb A ha
  refine ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP hK₀ w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R
  obtain ⟨n,h₃⟩ := h₂ c hc hc'
  obtain ⟨n',hr⟩ := Plan.word_width b m W C R
  refine ⟨max n n',?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₃ t ht (le_of_max_le_left hn)
  refine ⟨M,?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  obtain ⟨hs,hd⟩ := hr t (le_of_max_le_right hn) ht
  exact ⟨Z,Y,l,hl,Q,hQ.write hs hd⟩

#print axioms arbitrary_words

set_option maxHeartbeats 7400000 in
theorem arbitrary_local (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
        Q.Localized (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (Plan.Packet.Rate.threshold A₀ e m 1 T₀*t^b) (Plan.Packet.Rate.totalDensity A₀ e m*t^b)
          (Plan.Packet.Rate.totalError A₀ e m 1 T₀*t^b) := by
  obtain ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := arbitrary_words b hb A ha
  refine ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP hK₀ w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R
  obtain ⟨n,h₃⟩ := h₂ c hc hc'
  refine ⟨n,?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₃ t ht hn
  refine ⟨max M (2^(Plan.Packet.labelBits (c*t^b) (m*t^b))),?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM (le_of_max_le_left hp) hf hu
  exact ⟨Z,Y,l,hl,Q,hQ.localize (le_of_max_le_right hp)⟩

#print axioms arbitrary_local

set_option maxHeartbeats 7400000 in
theorem arbitrary_word (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
        Q.WithWord (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (J'*t^b) (C₀*(s₀*t^b)+s₀*t^b+(8*(v₀*t^b)+3)) (w₀*t^b)
          (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) := by
  obtain ⟨C₀,N₀,hC₀,hcells⟩ := Supply.supply (b+1)
  refine ⟨C₀,hC₀,?_⟩
  obtain ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := arbitrary_local b (by omega) A ha
  refine ⟨C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,?_⟩
  intro v hv P N e m T₀ hP hK₀ w W hw hW h₀ H hH
  obtain ⟨J,hJ,h₁⟩ := h v hv T₀ hP hK₀ w W hw hW h₀ H hH
  refine ⟨J,hJ,?_⟩
  intro T hT hT'
  obtain ⟨G,hG,h₂⟩ := h₁ T hT hT'
  refine ⟨G,hG,?_⟩
  intro r g c hc hc' j₀ price R
  obtain ⟨n,h₃⟩ := h₂ c hc hc'
  intro v₀ w₀ J' hj s₀ hs
  obtain ⟨n',hr⟩ := Gain.eventually_rank C₀
  refine ⟨max n (max n' (max N₀ s₀)),?_⟩
  intro t ht hn
  obtain ⟨M,hM⟩ := h₃ t ht (le_of_max_le_left hn)
  have hs' : 1 ≤ s₀ := by unfold Gain.allowance at hs;omega
  have hh : t ≤ s₀*t^b := (Nat.le_self_pow (show b ≠ 0 by omega) t).trans
    (Nat.le_mul_of_pos_left _ hs')
  have hb' := hr (s₀*t^b) (by omega) (by omega)
  refine ⟨M,?_⟩
  intro p _ hp Dreal Freal hf hu
  obtain ⟨Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  refine ⟨Z,Y,l,hl,Q,?_⟩
  have he : (W+2*C+7)*(C*t^(b+1)) = r*t^(b+1) := by dsimp [r];ring
  revert hQ
  revert Q
  rw [he]
  intro Q hQ
  exact Plan.bounded_word_at ht hb hQ hj hs (hcells (by omega) ht hh
    (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))) hb'

#print axioms arbitrary_word

end Cyclic.Orders.Joint.Response
end
