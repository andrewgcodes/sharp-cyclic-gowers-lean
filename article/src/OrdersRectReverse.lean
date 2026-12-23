import OrdersRectReverseWeak
import OrdersUnitsHigh
import OrdersControlReverseChain
import OrdersControlReversePrune

/-! A single downward step in the sparse reverse induction. The
variable term, including all its signs, is unchanged. The only loss
in probability comes from the one initial pattern restriction. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Variable Propagate
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

namespace Reverse

lemma assemble (k h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L d : ℕ}, 2 ≤ L → d ≤ L →
      ∀ (T : H → H → ℝ) (E : Params k H → Prop) (F : Fin d → H → ℝ), (∀ i, NP h L (F i)) →
      ∀ r : Params k H → Word k → Fin d → ℤ,
        (∀ c u i, |row (r c) u i| ≤ (2:ℤ)^L) →
        (∀ c, E c → ReverseEq F (r c) (fun w => T (slot w c)) c) →
        (∀ c, E c → ∀ u : Word k, u.card ≤ h →
          (npBalls H (h-1) L).near L (read F (row (r c) u))) →
        ReverseStage k (h-1) (L^C) T E := by
  obtain ⟨a,_,high⟩ := high_rows k h hh
  obtain ⟨C,hC,hsize⟩ := ((((Rate.self.mul Rate.self).add (Rate.self.pow a)).add
    (Rate.self.pow 5)).add Rate.self).add (Rate.const k)
  refine ⟨C,hC,?_⟩
  intro H _ L d hL hd T E F hF r hr he hnear
  have hbound : L*L + L^a + L^5 + L + k ≤ L^C := hsize _ hL
  let I := {y : Params k H × Word k // E y.1 ∧ y.2.card ≤ h}
  let z := fun i : I => row (r i.val.1) i.val.2
  obtain ⟨s,hs,P,hP,hp⟩ := basis_box hL hd F z (fun i => hr _ _)
    (fun i => hnear _ i.property.1 _ i.property.2)
  obtain ⟨t,ht,Q,hQ,hq⟩ := high hL hd F hF
  refine ⟨s+t,by omega,Fin.append P Q,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (hP _).mono (by omega)
    | right i => rw [Fin.append_right]; exact (hQ _).mono (by omega)
  intro c hc
  have hall (u : Word k) : Slots (L*L + L^a + L^5 + L) (Fin.append P Q) c
      (Moments.diff u (read F (row (r c) u)) c) := by
    by_cases hu : u.card ≤ h
    · let i : I := ⟨(c,u),hc,hu⟩
      exact ((Slots.face (c := c) (f := read F (z i)) (hp i) u).left Q).mono (by omega)
    · have hh' : Slots (L^a) Q c (Moments.diff u (read F (row (r c) u)) c) :=
        hq c u (by omega) (row (r c) u) (hr c u)
      exact (hh'.right P).mono (by omega)
  obtain ⟨v,hv,hev⟩ := lower_hit (he c hc) hall
  exact ⟨v,fun w i => (hv w i).trans (pow_le_pow_right₀ (by norm_num) hbound),hev⟩

end Reverse

theorem reverse_lower (k h j a b : ℕ) (hj : j < h) (he : Exact (h-1) a b) :
    ReverseStep k h j a b := by
  obtain ⟨s,_,prune⟩ := reverse_prune k
  obtain ⟨u,_,low⟩ := Reverse.weak k h j a b s hj he
  obtain ⟨v,_,assemble⟩ := Reverse.assemble k h (by omega)
  obtain ⟨C,hC,hsize⟩ := ((Rate.self.add (Rate.const k)).add (Rate.self.pow u)).pow v
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨B,hB⟩ := low L hL
  refine ⟨B,?_⟩
  intro p _ hp n _ hnL T E ht hevent stage
  obtain ⟨d,hd,F,hF,hit⟩ := stage
  obtain ⟨E',hsub,hpr,z,hz,hgood⟩ := prune hL hnL hd ht hevent hit
  obtain ⟨D,_,hD,ht'⟩ := ht
  let K := L+k+L^u
  have hK : L ≤ K := by unfold K; omega
  refine ⟨E',hsub,hpr,ReverseStage.mono ?_ (hsize L hL)⟩
  refine assemble (hL.trans hK) (hd.trans hK) T E' F (fun i => (hF i).mono hK) z ?_
    (fun c hc => (hgood c hc).1) ?_
  · exact fun c w i => (Reverse.row_bound (hz c) w i).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  · intro c hc w hw
    exact near_mono (hB hp hd F hF (z c) (fun u => T (slot u c))
      (fun _ => hD _ (ht' _)) (hgood c hc).2 w hw) (Nat.le_add_left _ _)

#print axioms reverse_lower
end Cyclic.Orders.Agreement
end
