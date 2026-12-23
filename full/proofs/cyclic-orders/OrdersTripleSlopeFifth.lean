import OrdersTripleSlopePrepared

/-! Triple slope fit from actual fifth uniformity. The
fine threshold and its cutoff are chosen before the input.
The later period gap can be increased after observing it. -/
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
theorem fifth_slopes (b : ℕ) (hb : 2 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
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
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
      ∃ Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b)
        (W*t^b) (horizon T (room C W H (draws b))*t^b) (draws b) (G*t^(2*b+2))
        (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p),
      ∃ Y : Z.Anchored (T*t^b) (room C W H (draws b)) J K t b,
      ∃ l ≤ Plan.totalCost B U v*t^b,
      ∃ Q : Y.Plan (U*t^b) (v*t^b) (P*t^b) (N*t^b) ((W+2*C+7)*(C*t^(b+1))) (2^l),
        Q.Prepared (e*t^b) (m*t^b) (w*t^b) (T₀*t^b) (c*t^b) (R*t^(2*b+2)) := by
  obtain ⟨C,L,K,U,B,D,hC,hL,hK,hU,hB,hD,h⟩ := fifth_integral b hb A ha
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
  intro p _ hp f hf hu
  obtain ⟨E,ξ,hE,Z,Y,l,hl,Q,hQ⟩ := hM hp hf hu
  refine ⟨E,ξ,hE,Z,Y,l,hl,Q,?_⟩
  have h₄ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have h₅ := Nat.mul_le_mul_right (t^b) hw
  have h₆ := Nat.mul_le_mul_right (t^b) hT'
  have h₇ := Nat.mul_le_mul_right (t^b) hc
  have h₈ := Nat.mul_le_mul_right (t^b) (show 9*c ≤ j₀ by unfold j₀;omega)
  simp only [add_mul,mul_assoc,one_mul] at h₅ h₆ h₇ h₈
  exact Plan.prepare hQ ((Plan.Packet.scale_third _ _ _ h₄).trans
    (Nat.mul_le_mul_right _ hP)) (by omega) (by omega) h₇ h₈

#print axioms fifth_slopes
end Cyclic.Orders.Joint.Response
end
