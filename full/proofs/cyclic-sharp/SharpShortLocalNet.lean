import SharpObstructionClockDefs
import SharpObstructionCover

/-! Finite nets for the suspended decoders. Each occupied ball of
the ambient half-radius cover contributes one admissible decoder,
so the clock-fibre identities and the original bounds hold exactly
at every centre. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Finset
open Control.Period (H)
open scoped Classical NNReal
set_option autoImplicit false

variable {d : ℕ}

theorem local_net (G : Model d) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Regular.Readout (H G)),
      (∀ B ∈ S, LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith L B) ∧
      ∀ F : Regular.Readout (H G), LocalTest G F → (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
        ∃ B ∈ S, ∀ x, ‖F x - B x‖ ≤ ε := by
  obtain ⟨S,hS⟩ := lipschitz_cover (H G) L (half_pos hε)
  let Good := fun B : Regular.Readout (H G) =>
    LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith L B
  let Occupied := fun A : Regular.Readout (H G) =>
    ∃ B, Good B ∧ ∀ x, ‖B x - A x‖ ≤ ε/2
  let T := S.filter Occupied
  have ht (A : T) : ∃ B, Good B ∧ ∀ x, ‖B x - A.val x‖ ≤ ε/2 :=
    (mem_filter.mp A.property).2
  choose B hB he using ht
  refine ⟨univ.image B,?_,?_⟩
  · intro F hF
    obtain ⟨A,_,rfl⟩ := mem_image.mp hF
    exact hB A
  intro F hf hu hl
  obtain ⟨A,hA,hclose⟩ := hS F hu hl
  let a : T := ⟨A,mem_filter.mpr ⟨hA,F,⟨hf,hu,hl⟩,hclose⟩⟩
  refine ⟨B a,mem_image_of_mem _ (mem_univ _),fun x => ?_⟩
  have hr : ‖A x - B a x‖ ≤ ε/2 := (norm_sub_rev _ _).le.trans (he a x)
  exact (norm_sub_le_norm_sub_add_norm_sub (F x) (A x) (B a x)).trans
    ((add_le_add (hclose x) hr).trans_eq (add_halves ε))

theorem local_net_norm (G : Model d) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Regular.Readout (H G)),
      (∀ B ∈ S, LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith L B) ∧
      ∀ F : Regular.Readout (H G), LocalTest G F → (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
        ∃ B ∈ S, ‖F - B‖ ≤ ε := by
  obtain ⟨S,hS,hs⟩ := local_net G L hε
  refine ⟨S,hS,?_⟩
  intro F hf hu hl
  obtain ⟨B,hB,he⟩ := hs F hf hu hl
  exact ⟨B,hB,(ContinuousMap.norm_le _ hε.le).mpr he⟩

#print axioms local_net
#print axioms local_net_norm
end Cyclic.Sharp.Obstruction
end
