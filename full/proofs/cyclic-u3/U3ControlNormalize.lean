import U3CoordTest
import GowersTransfer

/-! Normalizing the sum of the supremum norm and Lipschitz seminorm. -/
noncomputable section
namespace Cyclic.U3.Period
open Gowers
open scoped BigOperators
set_option autoImplicit false
variable {N D : ℕ} [NeZero N] {L η : ℝ} {f g : ZMod N → ℂ}

lemma normalize (h : Test D L g) (hl : 0 ≤ L) (hc : η * (1+L) ≤ corr f g) :
    Target D η f := by
  have ht : 0 < 1+L := by positivity
  exact (h.target hl (le_refl (corr f g))).mono le_rfl ((le_div_iff₀ ht).mpr hc)

lemma from_target (h : Target D η f) :
    ∃ g, Test D 1 g ∧ η ≤ corr f g := by
  obtain ⟨d,hd,u,hu,F,A,K,hA,hK,hAK,hF,hc⟩ := h
  exact ⟨_,⟨d,hd,u,hu,F,hF.mono (by linarith) (by linarith),fun _ => rfl⟩,hc⟩

#print axioms normalize
#print axioms from_target
end Cyclic.U3.Period
