import OrdersReturnLayerCharge

/-! Choose all auxiliary constants before the scale,
the prime and the function. -/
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


set_option maxHeartbeats 7800000 in
theorem fixed_readout (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C₀ C L W T H G J K U v P N e m w T₀ c R J' w₀ s₀ : ℕ,
    ∃ K₁ n : ℕ, 1 ≤ K₁ ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ e*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.WithReadout (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2))
          (J'*t^b) (K₁*t^b) (w₀*t^b)
          (Gain.rank C₀ s₀*t^(3*b)) (s₀*t^b) (K₁*t^(b+1)) := by
  obtain ⟨C₀,_,C,L,K,U,B,D,A₀,_,_,_,_,_,_,_,h⟩ := fifth_readout b hb A ha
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

#print axioms fixed_readout

end Cyclic.Orders.Joint.Response
end
