import OrdersMomentsCommonDefs
import OrdersShortAgreementN
import OrdersDescentNPBasic

/-! Restoring the direct correction after the lower common-list step.
Only the lower step has a pointwise exceptional set. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false

theorem common_from_direct {e k a b : ℕ} (he : 1 ≤ e) (hk : 1 ≤ k)
    (hp : CommonDirect e k a b) (hl : Common (e-1) k a b) : Common e k a b := by
  obtain ⟨A,hA,direct⟩ := hp
  obtain ⟨B,hB,lower⟩ := hl
  let C := A*B+e*k
  have hpos : 1 ≤ e*k := Nat.mul_pos he hk
  have hAB : A ≤ A*B := Nat.le_mul_of_pos_right _ hB
  have hC : A ≤ C := hAB.trans (Nat.le_add_right _ _)
  refine ⟨C,hA.trans hC,?_⟩
  intro L hL
  let M := L^A
  let R := M^B
  have hLM : L ≤ M := Nat.le_self_pow (by omega) _
  have hMR : M ≤ R := Nat.le_self_pow (by omega) _
  have hR : R+R ≤ L^C := by
    unfold C R M
    rw [pow_add, pow_mul L A B,← mul_two]
    exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow (by omega) _))
  have hR' : R+1 ≤ L^C :=
    (Nat.add_le_add_left (le_trans (by decide : 1 ≤ 2) (hL.trans (hLM.trans hMR))) R).trans hR
  obtain ⟨P,hP⟩ := direct L hL
  obtain ⟨Q,hQ⟩ := lower M (hL.trans hLM)
  refine ⟨max P Q,?_⟩
  intro p _ h η hη hsmall U hu g hg
  have hη₀ := (eps_pos L).le.trans hη
  have hη₁ : η ≤ (A:ℝ)*η := le_mul_of_one_le_left hη₀ (by exact_mod_cast hA)
  have hη₂ : (A:ℝ)*η ≤ C*η := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) hη₀
  have hη₃ : (B:ℝ)*(A*η) ≤ C*η := by
    rw [← mul_assoc,mul_comm (B:ℝ),← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hη₀
  obtain ⟨F,hF,E,hE,J,hJ,hres⟩ :=
    hP (le_of_max_le_left h) hη (hη₂.trans hsmall) hu g hg
  obtain ⟨f,hf,D,hD,hbad⟩ :=
    hQ (le_of_max_le_right h) ((eps_le hLM).trans (hη.trans hη₁)) (hη₃.trans hsmall)
      hJ (g-E) hres
  have hrC : R ≤ L^C := (Nat.le_succ _).trans hR'
  refine ⟨f,hf.mono hrC,F ∪ D,⟨?_,?_⟩,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add (hF.1.trans hMR) hD.1).trans hR)
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (hF.2 z hz).mono (hMR.trans hrC)
    · exact ((hD.2 z hz).degree (Nat.sub_le _ _)).mono hrC
  · refine (pr_mono ?_).trans (hbad.trans hη₃)
    intro x hnot hx
    apply hnot
    have htop := (hE x).weaken le_rfl hMR (subset_union_left (s₂ := D)) (Subset.refl _)
    have hlow := hx.weaken (Nat.sub_le e 1) le_rfl (subset_union_right (s₁ := F)) (Subset.refl _)
    have hsum := (htop.add hlow).mono hR'
    rw [Pi.sub_apply,← add_sub_assoc,add_sub_cancel] at hsum
    exact hsum

#print axioms common_from_direct
end Cyclic.Orders.Agreement
end
