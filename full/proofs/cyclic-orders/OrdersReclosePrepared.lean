import OrdersRecloseShadows

/-! Freeze all visible unary data while preserving
both the exact equations and every rank exponent of the
genuine triple graph. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open TripleSlope (companion entry)
open Refine (used)
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m r q a v : ℕ} [NeZero p]
    {S : Sheet p} {D E : Point (ZMod p) → Prop}
open Gowers
open Gowers.Glue (unit)
variable {F : Point (ZMod p) → ℝ}


structure Sheet.Prepared (S : Sheet p) (D : Point (ZMod p) → Prop)
    (F : Point (ZMod p) → ℝ) (n r q a : ℕ) : Prop where
  bounded : S.Bounded D n r q a
  realLift : S.Exact D F n
  ordinary : S.Ordinary D

theorem Sheet.Prepared.restrict (h : S.Prepared D F n r q a)
    (hs : ∀ x, E x → D x) : S.Prepared E F n r q a :=
  ⟨h.bounded.restrict hs,h.realLift.restrict hs,h.ordinary.restrict hs⟩

theorem Sheet.Prepared.mono (h : S.Prepared D F n r q a)
    {n' r' q' a' : ℕ} (hn : n ≤ n') (hr : r ≤ r') (hq : q ≤ q') (ha : a ≤ a') :
    S.Prepared D F n' r' q' a' :=
  ⟨h.bounded.mono hn hr hq ha,h.realLift.mono hn,h.ordinary⟩

set_option maxHeartbeats 7500000 in
theorem fifth_prepared (b : ℕ) (hb : 3 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ L n : ℕ, 1 ≤ L ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ Gowers.U 5 (fun x => (f x:ℂ)) →
    ∃ E ξ, Triple (Spectrum.cost 2*(A*t^b)) f E ξ ∧
    ∃ T : Point (ZMod p) → Prop, (∀ x, T x → E (toSteps p x)) ∧ eps (L*t^b) ≤ pr T ∧
      Separate3 T (fun z => ((ξ (toSteps p z)).val:ℝ)/p) ∧
      ∃ S : Sheet p, S.Prepared T (fun z => ((ξ (toSteps p z)).val:ℝ)/p)
        (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) := by
  obtain ⟨L,n,hL,h⟩ := fifth_sheet b hb A ha
  have hl : L ≤ 256*L := by omega
  refine ⟨256*L,n,by omega,?_⟩
  intro t ht hnt
  obtain ⟨M,hM⟩ := h t ht hnt
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,hE,T,hT,hp',hs,S,hS,hF⟩ := hM hp hf hu
  obtain ⟨D,hD,hd,hO⟩ := hS.cut hp'
  have hP : S.Prepared D (fun z => ((ξ (toSteps p z)).val:ℝ)/p)
      (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) :=
    ⟨hS.restrict hD,hF.restrict hD,hO⟩
  refine ⟨E,ξ,hE,D,fun x hx => hT x (hD x hx),?_,hs.restrict hD,S,
    hP.mono (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hl)
      (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_right _ hl)⟩
  refine le_trans ?_ hd
  apply one_div_le_one_div_of_le (by positivity)
  have he : 1 ≤ L*t^b := Nat.mul_pos hL (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_assoc 256]
  omega

#print axioms Sheet.Prepared.restrict
#print axioms Sheet.Prepared.mono
#print axioms fifth_prepared

end Cyclic.Orders.Joint.Response
end
