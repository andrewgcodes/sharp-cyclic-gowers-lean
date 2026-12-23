import OrdersShearIntegral

/-! Integral coordinates define a subgroup. Two shifts
that differ by an integer array give the same right coset
under the tensor homomorphism, without a continuity premise. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
variable {a b : Address k r} {t : Shifts k r} {P Q : Coefficients k r}
open ArrayLift (Whole)


def lattice (k r : ℕ) : Subgroup (State k r) where
  carrier := {x | IsGrid x.base ∧ IsIntegral x.poly}
  one_mem' := ⟨fun _ _ => Whole.zero,fun _ => Whole.zero⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨fun j i => (hx.1 j i).add (hy.1 j i),hy.2.sum (hx.2.shifted hy.1)⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.1.neg,(hx.2.shifted hx.1.neg).neg⟩

theorem lift_integral (hp : IsIntegral P) (ht : IsGrid t) :
    lift P t ∈ lattice k r := by
  refine ⟨ht,?_⟩
  change IsIntegral (shift t P - P)
  rw [sub_eq_add_neg]
  exact (hp.shifted ht).sum hp.neg

theorem lift_congr (hp : IsIntegral P) {u : Shifts k r} (htu : IsGrid (u-t)) :
    ∃ z ∈ lattice k r, lift P t * z = lift P u := by
  refine ⟨lift P (u-t),lift_integral hp htu,?_⟩
  rw [← lift_add,show t + (u-t) = u by abel]

def nearest (P : Coefficients k r) : Coefficients k r := fun a => (round (P a) : ℝ)

lemma nearest_integral (P : Coefficients k r) : IsIntegral (nearest P) :=
  fun a => ⟨round (P a),rfl⟩

lemma nearest_bound (P : Coefficients k r) (a : Address k r) :
    |(P-nearest P) a| ≤ 1/2 := abs_sub_round _

#print axioms lattice
#print axioms lift_integral
#print axioms lift_congr
#print axioms nearest_integral
#print axioms nearest_bound

end Cyclic.Orders.Joint.Shear
end
