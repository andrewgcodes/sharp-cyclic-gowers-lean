import OrdersRectExactFourCut

/-! The one-axis comparison. Pull the original form back to the
extended visible coordinates, then subtract the single simultaneous
affine readout on the opposite variable. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

namespace Axis

variable {p r r' s s' k K t A C : ℕ} {I : Type}
  {D D' : Domain p} {Z : ZMod p → Vec r} {Z' : ZMod p → Vec r'}
  {Y : ZMod p → Vec s} {Y' : ZMod p → Vec s'} {P T : Finset I} {i₀ : I}
  {Q : I → BiAffine r s} {U : I → BiAffine r' s'} {S : ZMod p → Prop}

lemma make_forms (hz : Refines Z Z') (hy : Refines Y Y') :
    ∃ B : I → BiAffine r' s', ∀ a x i, value Z' Y' B a x i =
      diff Z Y Q i₀ a x i - value Z' Y' U a x i := by
  obtain ⟨π,hπ⟩ := hz.1
  obtain ⟨σ,hσ⟩ := hy.1
  refine ⟨fun i => minus (pull (minus (Q i) (Q i₀)) π σ) (U i),fun a x i => ?_⟩
  simp only [value,diff,eval_minus,eval_pull,hπ,hσ]

lemma assemble [NeZero p] (hk : k ≤ C)
    (hD : ∀ y, D' y → D y) (hS : ∀ a, L D' a → S a)
    (hm : eps (C*t^8) ≤ pr D')
    (hz : Refines Z Z') (hy : Refines Y Y')
    (hl : Lifts (C*t^8) Z') (hr : Lifts (C*t^8) Y')
    (hf : Freiman (R D') Y') (ht : T ⊆ P) (hi : i₀ ∈ T) (hc : P.card ≤ 2^(C*t^17)*T.card)
    {c : ZMod p → I → Functional s'} (hcut : Cut (k*t^9) S (R D) Y' T (diff Z Y Q i₀) c)
    (hu : ∀ a, S a → ∀ x i, value Z' Y' U a x i = c a i (Y' x)) :
    ∃ B, Output C t D Z Y Q P D' Z' Y' T i₀ B U := by
  have H := hcut.mono (Nat.mul_le_mul_right (t^9) hk)
  obtain ⟨B,hB⟩ := make_forms (Q := Q) (U := U) (i₀ := i₀) hz hy
  refine ⟨B,⟨hD,hm,hl,hr,hz,hy,hf,ht,hi,hc,hB,?_,?_,?_⟩⟩
  · intro a ha x i
    rw [hu _ (hS _ ha)]
    exact H.bound _ (hS _ ha) _ _
  · have hrow : ∀ x, R D' x → R D x := by
      rintro x ⟨b,hb⟩
      exact ⟨b,hD _ hb⟩
    intro a ha x y hx hy hxy i hti
    rw [hB,hB,sub_sub_sub_comm,hu _ (hS _ ha),hu _ (hS _ ha)]
    exact H.correct _ (hS _ ha) i hti x y (hrow _ hx) (hrow _ hy) hxy
  · intro a b ha hb he x i
    have hh : c a = c b := by
      apply H.same _ _ (hS a ha) (hS b hb)
      intro y hy i hti
      rw [diff,diff,sub_sub_sub_comm]
      exact whole_sub (he _ hy _ (ht hti)) (he _ hy _ (ht hi))
    rw [hu _ (hS _ ha),hu _ (hS _ hb),hh]

end Axis

open Axis in
theorem axis_step (hc : RowCover) (hh : Halving) (hs : SlopeExpansion) : Axis.Step := by
  intro A hA
  obtain ⟨k,hk,h⟩ := Axis.cuts hc hh hs A hA
  obtain ⟨K,_,hread⟩ := Axis.readout k (hA.trans hk)
  let C := K+2*A+2*k+4
  have hkc : k ≤ C := by unfold C; omega
  have hKc : K ≤ C := by unfold C; omega
  refine ⟨C,by omega,?_⟩
  intro t ht
  obtain ⟨N,hN⟩ := h _ ht
  refine ⟨N,?_⟩
  intro p _ hp I fin r s D Z Y Q f P hP hin
  obtain ⟨T,i₀,S,s',Y',c,hT,hi,hcount,hrows,hpop,hY,hY',hcut⟩ := hN hp P hP hin
  have ht' : 2 ≤ t^8 := ht.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨r',Z',E,U,hZ',hZ,hE,he,heq⟩ := hread _ ht' Y' c
    (hin.left.mono (Nat.mul_le_mul_right _ hk)) hpop hcut.free
  obtain ⟨D',hsub,hleft,hpr,hl⟩ := restrict_domain he (fun a ha => hrows a (hE a ha)) hY
  have hm : eps (C*t^8) ≤ pr D' := by
    refine (eps_le ?_).trans hpr
    unfold C
    rw [add_mul,add_mul,add_mul,mul_assoc 2 k]
    omega
  have hcut' : Cut (k*t^9) E (R D) Y' T (Axis.diff Z Y Q i₀) c := by
    refine ⟨?_,fun a ha => hcut.bound a (hE a ha),
      fun a ha => hcut.correct a (hE a ha),fun a b ha hb => hcut.same a b (hE a ha) (hE b hb)⟩
    exact fun a b c d ha hb hc hd => hcut.free a b c d (hE a ha) (hE b hb) (hE c hc) (hE d hd)
  obtain ⟨B,hB⟩ := Axis.assemble hkc hsub hleft hm hZ' hY'
    (hZ.mono (Nat.mul_le_mul_right _ hKc)) (hY.mono (Nat.mul_le_mul_right _ hkc)) hl hT hi
    (hcount.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ hkc)))) hcut' heq
  exact ⟨r',s',D',Z',Y',T,i₀,B,U,hB⟩

#print axioms axis_step
end Cyclic.Orders.NearFour.Exact
end
