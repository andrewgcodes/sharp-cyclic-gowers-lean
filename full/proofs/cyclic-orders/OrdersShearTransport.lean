import OrdersShearCoordinates

/-! Transport the group operation and the coordinate
lattice together. At the level of arbitrary coefficient
arrays every integer entry is tested once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)


def join (k r : ℕ) (x y : Vec (dim k r)) :=
  pack k r ((pack k r).symm x * (pack k r).symm y)

lemma unpack_join (x y : Vec (dim k r)) :
    (pack k r).symm (join k r x y) = (pack k r).symm x * (pack k r).symm y :=
  Equiv.symm_apply_apply _ _

theorem join_assoc (k r : ℕ) (x y z : Vec (dim k r)) :
    join k r (join k r x y) z = join k r x (join k r y z) := by
  apply (pack k r).symm.injective
  simp only [unpack_join,mul_assoc]

theorem pack_integral (x : State k r) :
    Nil.integral (pack k r x) ↔ x ∈ lattice k r := by
  constructor
  · intro h
    have ht (a : Slot k r) : ArrayLift.Whole (read x a) := by
      rw [← pack_key]
      exact h _
    refine ⟨fun j i => ht (.inl (j,i)),?_⟩
    intro a
    by_cases ha : 1 ≤ blanks a
    · exact ht (.inr ⟨a,ha⟩)
    rw [x.valid a (by omega)]
    exact ArrayLift.Whole.zero
  intro h i
  change ArrayLift.Whole (read x (order k r i))
  cases order k r i with
  | inl a => exact h.1 a.1 a.2
  | inr a => exact h.2 a.val

lemma unpack_integral (v : Vec (dim k r)) :
    (pack k r).symm v ∈ lattice k r ↔ Nil.integral v := by
  rw [← pack_integral,Equiv.apply_symm_apply]

theorem join_integral (k r : ℕ) {x y : Vec (dim k r)}
    (hx : Nil.integral x) (hy : Nil.integral y) : Nil.integral (join k r x y) :=
  (pack_integral _).mpr ((lattice k r).mul_mem ((unpack_integral x).mpr hx)
    ((unpack_integral y).mpr hy))

#print axioms unpack_join
#print axioms join_assoc
#print axioms pack_integral
#print axioms unpack_integral
#print axioms join_integral

end Cyclic.Orders.Joint.Shear
end
