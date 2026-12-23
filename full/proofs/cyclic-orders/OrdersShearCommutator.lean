import OrdersShearMixed

/-! Read both orientations of the group commutator on
all pairs of sorted axes. The choice of the output letter
and its sign is independent of both real parameters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {a : Faces k r 1} {u : Fin k × Fin r}


def bracket (a b : Slot k r) (s t : ℝ) :=
  (atom a s * atom b t) * (atom b t * atom a s)⁻¹

lemma bracket_trivial {a b : Slot k r} (s t : ℝ)
    (h : atom a s * atom b t = atom b t * atom a s) : bracket a b s t = 1 := by
  rw [bracket,h,mul_inv_cancel]

theorem bracket_cases (a b : Slot k r) :
    (∀ s t, bracket a b s t = 1) ∨
    (∃ c : Slot k r, ∀ s t, bracket a b s t = atom c (s*t)) ∨
    (∃ c : Slot k r, ∀ s t, bracket a b s t = atom c (-(s*t))) := by
  rcases a with u|a <;> rcases b with v|b
  · exact Or.inl fun s t => bracket_trivial s t (travel_comm u v s t)
  · by_cases h : b.val u.1 = some u.2
    · refine Or.inr (Or.inr ⟨.inr ⟨eraseAt b.val u.1,erased_proper h⟩,fun s t => ?_⟩)
      rw [bracket,swap_reverse h s t,mul_assoc,mul_inv_cancel,mul_one]
    exact Or.inl fun s t => bracket_trivial s t (commute_unused h t s).symm
  · by_cases h : a.val v.1 = some v.2
    · refine Or.inr (Or.inl ⟨.inr ⟨eraseAt a.val v.1,erased_proper h⟩,fun s t => ?_⟩)
      rw [bracket,swap_used h s t,mul_assoc,mul_inv_cancel,mul_one]
    exact Or.inl fun s t => bracket_trivial s t (commute_unused h s t)
  exact Or.inl fun s t => bracket_trivial s t (term_comm a b s t)

#print axioms bracket_trivial
#print axioms bracket_cases

end Cyclic.Orders.Joint.Shear
end
