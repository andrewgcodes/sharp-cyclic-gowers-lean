import OrdersControlOperatorPairing
import OrdersHaarDefs

/-!
# Passing a witness back through the adjoint

Intersecting its ideal with the diagonal kernel costs at most the
codimension of the paired ideal. A translated second projection needs
no additional loss because the ideals are normal.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Module
set_option autoImplicit false
variable {d R D : ℕ} {δ : ℝ} {G : Model d}
  {L : Submodule ℚ (VecQ (dim G))} {f g : G.Readout}

def AdjointTransfer (G : Model d) (L : Submodule ℚ (VecQ (dim G))) (f g : G.Readout) : Prop :=
  ∀ J : Submodule ℚ (VecQ d), G.ideal J →
    ∀ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) → G.invariantBy J A →
      ∃ B : G.Readout, (∀ x, ‖B x‖ ≤ 1) ∧ G.invariantBy (J ⊓ K G L) B ∧
        G.pairing g A = G.pairing f B

theorem AdjointTransfer.bound (h : AdjointTransfer G L f g)
    (J : Submodule ℚ (VecQ d)) (hJ : G.ideal J)
    (A : G.Readout) (ha : ∀ x, ‖A x‖ ≤ 1) (hi : G.invariantBy J A)
    (hp : δ ≤ ‖G.pairing g A‖) :
    ∃ B : G.Readout, (∀ x, ‖B x‖ ≤ 1) ∧ G.invariantBy (J ⊓ K G L) B ∧
      δ ≤ ‖G.pairing f B‖ := by
  obtain ⟨B,hb,he,hq⟩ := h J hJ A ha hi
  exact ⟨B,hb,he,hp.trans_eq (congrArg norm hq)⟩

theorem AdjointTransfer.capture (h : AdjointTransfer G L f g) (hL : (H G).ideal L)
    (hR : finrank ℚ (VecQ (dim G) ⧸ L) ≤ R) (hc : G.Capture g D δ) :
    G.Capture f (D+R) δ := by
  obtain ⟨J,hJ,hD,A,hA,hi,hp⟩ := hc
  refine ⟨J ⊓ K G L,hJ.inf (K_ideal G L hL),?_,h.bound J hJ A hA hi hp⟩
  exact (codim_inf_le _ _).trans (Nat.add_le_add hD ((codim_K G L).trans hR))

#print axioms AdjointTransfer.bound
#print axioms AdjointTransfer.capture
end Cyclic.Orders.Nil.Pair
