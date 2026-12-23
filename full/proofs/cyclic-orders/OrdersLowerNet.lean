import OrdersLowerClock

/-! Finite nets for the suspended decoders. Each occupied ball of
the ambient half-radius cover contributes one admissible decoder,
so the clock-fibre identities and the original bounds hold exactly
at every centre. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open Period (H tick tick_mul)
open scoped Classical NNReal
set_option autoImplicit false
open Sharp (Z)

variable {d : ℕ}

theorem local_net (G : Model d) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ((H G).Readout),
      (∀ B ∈ S, LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith L B) ∧
      ∀ F : (H G).Readout, LocalTest G F → (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
        ∃ B ∈ S, ∀ x, ‖F x - B x‖ ≤ ε := by
  obtain ⟨S,hS⟩ := lipschitz_cover (H G) L (half_pos hε)
  let Good := fun B : (H G).Readout =>
    LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith L B
  let Occupied := fun A : (H G).Readout =>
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

#print axioms local_net
end Cyclic.Orders.Nil.Lower
end
