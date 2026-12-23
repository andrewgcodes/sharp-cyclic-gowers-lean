import OrdersMetricFifthRate

/-! Retain three simultaneous companion charts on
the integer return of the fifth-norm argument. All preceding
spectral and recurrence data are kept. -/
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
theorem fifth_pairs (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.WithPairs (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (J'*t^b) (K₁*t^b) (w₀*t^b)
          (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) (K₁*t^(b+1)) := by
  obtain ⟨C₀,hC₀,C,L,K,U,B,D,A₀,hC,hL,hK,hU,hB,hD,hA₀,h⟩ := fifth_word b hb A ha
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
  intro p _ hp f hf hu
  obtain ⟨E,ξ,hE,Z,Y,l,hl,Q,hQ⟩ := hM (le_of_max_le_left hp) hf hu
  have hd := pair_density C₀ s₀ t b v₀ (by omega)
  have hpair : Plan.PairAt p (C₀*(s₀*t^b)+s₀*t^b+(8*(v₀*t^b)+3)) (w₀*t^b)
      (K₁*t^(b+1)) (K₁*t^b) (m*(2*R)*t^(3*b+2)) :=
    hM' (le_of_max_le_right hp) hd le_rfl
  exact ⟨E,ξ,hE,Z,Y,l,hl,Q,hQ.attach hpair le_rfl⟩

#print axioms fifth_pairs

end Cyclic.Orders.Joint.Response
end
