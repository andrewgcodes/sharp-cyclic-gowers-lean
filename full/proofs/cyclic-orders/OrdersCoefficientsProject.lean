import OrdersCoefficientsBasis

/-! Project out all low-bit discrepancies with small readout. The
projection is short on the whole short coordinate ball and its
pointwise change in the readout has controlled cost and height. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Short Denom.Exact Network.RankBound
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {L t d e : ℕ} {B : Balls V} {P : Fin e → V}

lemma combo_thick (hB : Lift.Stable B) (hL : 2 ≤ L) (hd : d ≤ L)
    {x : Fin d → ℚ} (hx : SmallVec (2^L) x) {f : Fin d → V}
    (hf : ∀ i, Thick B t (RBox L P) (f i)) :
    Thick B (d*t) (RBox (L^5) P) (∑ i, x i • f i) := by
  unfold Thick at hf
  choose g hg he using hf
  refine ⟨_,box_combo_bits hL hd hx hg,?_⟩
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  have h := Lift.sum_near B _ (fun i => hB (x i) (he i)) univ
  rwa [card_univ,Fintype.card_fin] at h

theorem project (hB : Lift.Stable B) (hL : 2 ≤ L) (hd : d ≤ L) (P : Fin e → V)
    (M : (Fin d → ℚ) →ₗ[ℚ] V) :
    ∃ π : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ), ∀ x, SmallVec (2^L) x →
      SmallVec (2^(L^100)) (π x) ∧
      Thick B (L^100*t) (RBox (L^100) P) (M x - M (π x)) ∧
      (Thick B t (RBox L P) (M x) → π x = 0) := by
  let S := {x : Fin d → ℚ // SmallVec (2^L) x ∧ Thick B t (RBox L P) (M x)}
  let v := fun x : S => x.val
  obtain ⟨r,hr,u,A,ha,he⟩ := basis_map hL hd v (fun x => x.property.1)
  let R := (Fintype.linearCombination ℚ (v ∘ u)).comp A
  have h6 : L ≤ L^6 := Nat.le_self_pow (by decide) _
  have h30 : L ≤ L^30 := Nat.le_self_pow (by decide) _
  have h100 : L^30 ≤ L^100 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨LinearMap.id - R,fun x hx => ?_⟩
  have hR : R x = ∑ i, A x i • v (u i) := Fintype.linearCombination_apply ℚ (v ∘ u) (A x)
  have hrx : SmallVec (2^(L^30)) (R x) := by
    rw [hR,show L^30 = (L^6)^5 by ring]
    exact std_combo (hL.trans h6) (hr.trans (hd.trans h6)) (ha x hx) _
      (fun i => (u i).property.1.bits_mono h6)
  rw [LinearMap.sub_apply,LinearMap.id_apply]
  refine ⟨?_,?_,?_⟩
  · have h := box_sub_bits (hL.trans h30)
      ((standard _).mpr (hx.bits_mono h30)) ((standard _).mpr hrx)
    rw [← pow_mul] at h
    exact ((standard _).mp h).bits_mono (Nat.pow_le_pow_right (by omega) (by decide))
  · rw [map_sub,sub_sub_cancel,hR,map_sum]
    simp only [map_smul]
    have h := combo_thick (P := P) hB (hL.trans h6) (hr.trans (hd.trans h6)) (ha x hx)
      (f := fun i => M (v (u i))) (fun i => (u i).property.2.mono le_rfl
        (fun _ h => h.mono h6))
    rw [← pow_mul] at h
    exact h.mono (Nat.mul_le_mul_right _ (hr.trans (hd.trans (h30.trans h100))))
      (fun _ h => h.mono h100)
  · intro hh
    rw [hR,he x (Submodule.subset_span (Set.mem_range_self (f := v) ⟨x,hx,hh⟩)),sub_self]

#print axioms project
end Cyclic.Orders.Coefficients
end
