import SharpNetworkDichotomyKernel
import SharpDenomObstruction

/-! Either an integral horizontal character vanishes on the target
image, or every central displacement can be made while keeping the
competitor fixed. The target needs at least one time coordinate. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d e r : ℕ} {G : Model d} {J : Model e}

theorem dichotomy (hr : 0 < r) (π : G.Hom (model r)) (ψ : G.Hom J)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) (he : e < dim r) :
    (∃ l, Horizontal (model r) l ∧ ∀ x, pairing l (π.toFun x) = 0) ∨
    ∀ c, ∃ x, π.toFun x = center r c ∧ ψ.toFun x = 0 := by
  rcases Joint.horizontal π hπ with h|h
  · exact Or.inl h
  right
  have hs : Function.Surjective π.toFun := by
    apply Joint.onto_vec
    apply horizontal_top_part hr
    intro a
    obtain ⟨x,hx⟩ := h a
    exact ⟨π.toFun x,MonoidHom.mem_range.mpr ⟨G.ofVec x,rfl⟩,hx⟩
  let _ : (Joint.image π ψ).Normal := Joint.image_normal π ψ hs
  intro c
  exact (Joint.mem_image π ψ _).mp (normal_center (Joint.image π ψ)
    (Joint.image_nontrivial π ψ hπ hψ hs he) (Joint.image_powers π ψ hπ hψ) c)

#print axioms dichotomy

end Cyclic.Sharp.Obstruction
end
