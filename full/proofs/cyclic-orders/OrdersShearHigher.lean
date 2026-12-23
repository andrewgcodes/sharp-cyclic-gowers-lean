import OrdersShearOrder

/-! Above weight one, every coordinate is a shear.
Reading the sorted position of a proper monomial gives a
surjection onto each higher cumulative layer. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)


def shearIndex (hi : 1 ≤ i) (a : Faces k r i) : Layer (grade k r) i :=
  ⟨key (k:=k) (r:=r) (.inr ⟨a.val,hi.trans a.property⟩),by
    rw [grade_key]
    exact a.property⟩

lemma higher_onto (hi : 2 ≤ i) :
    Function.Surjective (shearIndex (k:=k) (r:=r) (le_trans (by decide : 1 ≤ 2) hi)) := by
  rintro ⟨x,hx⟩
  change i ≤ weight (order k r x) at hx
  cases he : order k r x with
  | inl u =>
    rw [he] at hx
    change i ≤ 1 at hx
    omega
  | inr a =>
    rw [he] at hx
    refine ⟨⟨a.val,hx⟩,Subtype.ext ?_⟩
    change (order k r).symm (.inr a) = x
    exact (order k r).symm_apply_eq.mpr he.symm

theorem high_card (k r : ℕ) (hi : 2 ≤ i) :
    Fintype.card (Layer (grade k r) i) ≤ Fintype.card (Faces k r i) :=
  Fintype.card_le_of_surjective _ (higher_onto hi)

theorem last_card (r : ℕ) (hk : 2 ≤ k) :
    Fintype.card (Layer (grade k r) k) ≤ 1 :=
  (high_card k r hk).trans (faces_top k r)

theorem first_card (k r : ℕ) :
    Fintype.card (Layer (grade k r) 1) ≤ k*r + 2^k * (r+1)^(k-1) := by
  have h := Fintype.card_le_of_injective
    (fun x : Layer (grade k r) 1 => x.val) Subtype.val_injective
  rw [Fintype.card_fin] at h
  exact (h.trans_eq (dim_eq k r)).trans (Nat.add_le_add_left (faces_bound k r 1) _)

#print axioms higher_onto
#print axioms high_card
#print axioms last_card
#print axioms first_card

end Cyclic.Orders.Joint.Shear
end
