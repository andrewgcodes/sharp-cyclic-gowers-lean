import OrdersGowersLowerKernel
import OrdersDenomLowerRigidity

/-! Dichotomy for continuous joint morphisms into the shift model and
a competitor. When the projection is full, translating the target
centre alone is possible. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Sharp.Vertical
open scoped Classical
set_option autoImplicit false
variable {d e m r : ℕ} {G : Model d} {J : Model e}

theorem dichotomy (hm : 1 ≤ m) (hr : 1 ≤ r)
    (π : G.Hom (model m r)) (ψ : G.Hom J)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) (he : e < dim m r) :
    (∃ l, Horizontal (model m r) l ∧ ∀ x, pairing l (π.toFun x) = 0) ∨
    ∀ c, ∃ x, π.toFun x = center m r c ∧ ψ.toFun x = 0 := by
  rcases Joining.horizontal π hπ with h|h
  · exact Or.inl h
  right
  have hs : Function.Surjective π.toFun := by
    apply Joining.onto_vec
    apply horizontal_top hm hr
    intro a
    obtain ⟨x,hx⟩ := h a
    exact ⟨π.toFun x,MonoidHom.mem_range.mpr ⟨G.ofVec x,rfl⟩,hx⟩
  let _ : (Joining.image π ψ).Normal := Joining.image_normal π ψ hs
  intro c
  exact (Joining.mem_image π ψ _).mp (normal_center hm hr (Joining.image π ψ)
    (Joining.image_nontrivial π ψ hπ hψ hs he) (Joining.image_powers π ψ hπ hψ) c)

#print axioms dichotomy
end Cyclic.Orders.Nil.Lower
end
