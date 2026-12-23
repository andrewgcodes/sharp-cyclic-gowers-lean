import OrdersShearRawHeight

/-! Both unit heights and the signed axis property hold
in the ordered model. Its weight function is the one used
in the cumulative layer count. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)


theorem unit_heights (k r : ℕ) :
    (raw k r).model.Rationality 1 ∧ (raw k r).model.PresentationHeight 1 :=
  (raw k r).heights (unit_comm k r)

theorem realized (k r : ℕ) : (raw k r).model.Realized :=
  Nil.Model.realized _ (unit_heights k r).1 (unit_heights k r).2

theorem signed_axes (k r : ℕ) : ArrayLift.SignedAxes (raw k r).model := by
  intro a b
  have ht := unit_comm k r
  simp only [(raw k r).commAxis_eq ht]
  rcases ht a b with h|⟨c,h⟩|⟨c,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨c,Or.inl h⟩
  exact Or.inr ⟨c,Or.inr h⟩

theorem model_layers {l e : ℕ} (hn : 1 ≤ n) (hr : r ≤ A*n^e) (hk : 2 ≤ k)
    (he : 1 ≤ e) (hl : 1+e*(k-1) ≤ l) :
    profile (raw k r).model.w l (layerConstant k A) n :=
  profile_of_width hn hr hk he hl

theorem model_top (r : ℕ) (hk : 2 ≤ k) :
    Fintype.card (Layer (raw k r).model.w k) ≤ 1 :=
  last_card r hk

#print axioms unit_heights
#print axioms realized
#print axioms signed_axes
#print axioms model_layers
#print axioms model_top

end Cyclic.Orders.Joint.Shear
end
