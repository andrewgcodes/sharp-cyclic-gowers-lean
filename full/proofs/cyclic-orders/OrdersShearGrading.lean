import OrdersShearOrderedLaw

/-! The weight of each translated coefficient is valid
in any grading of the parameter space. The initial tensor
may have full monomials outside the proper shear group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (Grading curveGrading)
variable {X : Type} (D : Grading X) {t : X → Shifts k r}


def translation (u : Shifts k r) : State k r := ⟨u,0,fun _ _ => rfl⟩

lemma translation_grade (ht : ∀ j i, D.deg 1 (fun x => t x j i))
    (a : Fin (dim k r)) :
    D.deg (grade k r a) (fun x => pack k r (translation (t x)) a) := by
  change D.deg (weight (order k r a)) (fun x => read (translation (t x)) (order k r a))
  cases order k r a with
  | inl u => exact ht u.1 u.2
  | inr b => exact D.const 0

lemma entry_grade (ht : ∀ j i, D.deg 1 (fun x => t x j i))
    (a b : Address k r) : D.deg (blanks b) (fun x => entry (t x) a b) := by
  by_cases h : Erases a b
  · let p := fun x => pack k r (translation (t x))
    have hp := translation_grade D ht
    have hh := (entry_formula a b).1.grading D (x:=p) (y:=p) hp hp
    have hl : (removed a b).card ≤ blanks b := by have := h.balance; omega
    simpa only [p,Equiv.symm_apply_apply,translation] using D.mono hl hh
  have he (x : X) : entry (t x) a b = 0 := by
    by_contra hn
    exact h (entry_erases hn)
  simp only [he]
  exact D.const 0

lemma shifted_grade (ht : ∀ j i, D.deg 1 (fun x => t x j i))
    (P : Coefficients k r) (b : Address k r) :
    D.deg (blanks b) (fun x => shift (t x) P b) :=
  D.sum (s:=univ) (f:=fun a x => P a * entry (t x) a b)
    (fun a _ => D.scale _ (entry_grade D ht a b))

theorem packed_grade (ht : ∀ j i, D.deg 1 (fun x => t x j i))
    (P : Coefficients k r) (a : Fin (dim k r)) :
    D.deg (grade k r a) (fun x => pack k r (lift P (t x)) a) := by
  change D.deg (weight (order k r a)) (fun x => read (lift P (t x)) (order k r a))
  cases order k r a with
  | inl u => exact ht u.1 u.2
  | inr b => exact D.sub (shifted_grade D ht P b.val) (D.const (P b.val))

#print axioms translation_grade
#print axioms entry_grade
#print axioms shifted_grade
#print axioms packed_grade

end Cyclic.Orders.Joint.Shear
end
