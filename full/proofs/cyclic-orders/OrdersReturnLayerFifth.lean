import OrdersReturnLayerMono

/-! A single popular restriction of the genuine
fifth-norm frequency graph. All parameters governing the
presentation are chosen before the function and prime. -/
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
variable {p n r s k n' r' s' k' : ℕ} {S : Sheet p}
    {E : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}


set_option maxHeartbeats 7500000 in
theorem fifth_sheet (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ L n : ℕ, 1 ≤ L ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
    ∃ T : Point (ZMod p) → Prop, (∀ x, T x → E (toSteps p x)) ∧ eps (L*t^b) ≤ pr T ∧
      Separate3 T (fun z => ((ξ (toSteps p z)).val:ℝ)/p) ∧
      ∃ S : Sheet p, S.Bounded T (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) ∧
        S.Exact T (fun z => ((ξ (toSteps p z)).val:ℝ)/p) (L*t^b) := by
  obtain ⟨C₀,C,L₀,W,T,H,G,J,K,U,v,P,N,e,m,w,T₀,c,R,J',w₀,s₀,K₁,n,_,h⟩ :=
    fixed_readout b hb A ha
  let L₁ := bitCharge b e m c K₁ w₀ s₀ R T₀ J'
  let r := (W+2*C+7)*C + K₁
  let L := 1+L₁+r+2*R+Gain.rank C₀ s₀+K₁
  refine ⟨L,n,by unfold L;omega,?_⟩
  intro t ht hnt
  obtain ⟨M,hM⟩ := h t ht hnt
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,hE,Z,Y,l,_,Q,hQ⟩ := hM hp hf hu
  obtain ⟨hd,hr⟩ := log_charge hb ht m R
  obtain ⟨_,h₁,h₂⟩ := bit_charge (b:=b) ht e m c K₁ w₀ s₀ R T₀ J'
  obtain ⟨T',hT,hp',hs,S,hS,hF⟩ := hQ.expose hd hr h₁ h₂
  have hl : L₁*t^b ≤ L*t^b := Nat.mul_le_mul_right _ (by unfold L;omega)
  refine ⟨E,ξ,hE,T',hT,le_trans ?_ hp',hs,S,hS.mono hl ?_ ?_ ?_,hF.mono hl⟩
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by unfold L;omega)))
  · rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold L r;omega)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold L;omega)
  · exact Nat.mul_le_mul_right _ (by unfold L;omega)

#print axioms fifth_sheet

end Cyclic.Orders.Joint.Response
end
