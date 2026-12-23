import OrdersTensorRates

/-! The actual real fifth-norm input with the
projected pair condition and the corrected upper lift at
the original power scale. The table is unchanged. -/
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


open Reclose (Retraction)

set_option maxHeartbeats 5000000 in
theorem fifth_reclosed (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ L C n : ℕ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
    ∃ T : Point (ZMod p) → Prop, (∀ x, T x → E (toSteps p x)) ∧ eps (C*t^b) ≤ pr T ∧
      Separate3 T (fun z => ((ξ (toSteps p z)).val:ℝ)/p) ∧
      ∃ S : Sheet p, S.Prepared T (fun z => ((ξ (toSteps p z)).val:ℝ)/p)
        (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) ∧
      ∃ γ U m, S.q+S.width+m ≤ C*t^(2*b+2) ∧
      ∃ ω : Fin m → Vec (S.q+S.width), S.Projected γ U (L*t^b+2) T ∧
        ∃ J : ∀ i, Retraction (S.kernelAt γ U (L*t^b+2) i),
          S.Reclosed ω (S.kernelAt γ U (L*t^b+2)) J T
            (fun z => ((ξ (toSteps p z)).val:ℝ)/p) (2^(C*t^b)) := by
  obtain ⟨L,n,hL,h⟩ := fifth_prepared b hb A ha
  let P := layerPrice L
  let H := P+(2*b+2)
  have hP : 1 ≤ P := by unfold P layerPrice;omega
  obtain ⟨B,hB,hb'⟩ := reclosure (2*b+2) P hP
  let C := P+(B+2*L+2*H+12)+(8*L+15)
  refine ⟨L,C,n,hL,by unfold C;omega,?_⟩
  intro t ht hnt
  obtain ⟨M,hM⟩ := h t ht hnt
  let u := H*t^b
  let N := L*t^b + L*t^(b+1) + 2
  refine ⟨max M (max (2^(bitsFor (L*t^b) u+3)) (2^(N^5)+1)),?_⟩
  intro p _ hp f hf hu
  obtain ⟨hp₀,hp₁,hp₂⟩ := (show M ≤ p ∧ 2^(bitsFor (L*t^b) u+3) ≤ p ∧
      2^(N^5)+1 ≤ p by simpa only [max_le_iff] using hp)
  obtain ⟨E,ξ,hE,D,hD,hd,hs,S,hS⟩ := hM hp₀ hf hu
  obtain ⟨T,hT,hp',γ,U,m,hr,ω,hW,J,hJ⟩ := hb' t ht hS hs hd
    (layer_price L t b ht) (layer_log hb ht P) hp₁ hp₂
  refine ⟨E,ξ,hE,T,fun x hx => hD x (hT x hx),?_,hs.restrict hT,S,hS.restrict hT,γ,U,m,
    hr.trans ((layer_price L t b ht).trans (Nat.mul_le_mul_right _ (by unfold C;omega : P ≤ C))),
    ω,hW,J,?_⟩
  · apply le_trans _ hp'
    apply eps_le
    have h₀ : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
    apply le_trans _ (Nat.mul_le_mul_right (t^b) (by unfold C;omega : 8*L+15 ≤ C))
    rw [add_mul,mul_assoc 8]
    omega
  intro x hx
  obtain ⟨e,he,hy⟩ := hJ x hx
  refine ⟨e,he.trans (pow_le_pow_right₀ (by norm_num) ?_),hy⟩
  exact (reclose_cost hb ht H B L).trans (Nat.mul_le_mul_right _ (by unfold C;omega))

#print axioms fifth_reclosed

end Cyclic.Orders.Joint.Response
end
