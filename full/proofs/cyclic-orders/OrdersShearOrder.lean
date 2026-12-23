import OrdersShearLattice

/-! Add the translation axes and order all coordinates
by weight. A translation has weight one, and each shear
has weight equal to its number of missing slots. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)


abbrev Slot (k r : ℕ) := (Fin k × Fin r) ⊕ Faces k r 1

def dim (k r : ℕ) := Fintype.card (Slot k r)

def weight : Slot k r → ℕ
  | .inl _ => 1
  | .inr a => blanks a.val

def enumeration (k r : ℕ) : Fin (dim k r) ≃ Slot k r :=
  (Fintype.equivFin (Slot k r)).symm

def order (k r : ℕ) : Fin (dim k r) ≃ Slot k r :=
  (Tuple.sort (fun i => weight (enumeration k r i))).trans (enumeration k r)

def key (a : Slot k r) := (order k r).symm a

def grade (k r : ℕ) (a : Fin (dim k r)) := weight (order k r a)

lemma grade_sorted (k r : ℕ) : Monotone (grade k r) :=
  Tuple.monotone_sort (fun i => weight (enumeration k r i))

lemma grade_key (a : Slot k r) : grade k r (key a) = weight a := by
  rw [grade,key,Equiv.apply_symm_apply]

lemma grade_pos (a : Fin (dim k r)) : 1 ≤ grade k r a := by
  unfold grade
  cases order k r a with
  | inl u => exact le_rfl
  | inr b => exact b.property

lemma grade_bound (a : Fin (dim k r)) : grade k r a ≤ k := by
  unfold grade
  cases order k r a with
  | inl u => exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt u.1.isLt)
  | inr b => exact blanks_le _

theorem dim_eq (k r : ℕ) : dim k r = k*r + Fintype.card (Faces k r 1) := by
  rw [dim,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

#print axioms grade_sorted
#print axioms grade_key
#print axioms grade_pos
#print axioms grade_bound
#print axioms dim_eq

end Cyclic.Orders.Joint.Shear
end
