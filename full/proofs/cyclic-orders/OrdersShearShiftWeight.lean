import OrdersShearEntryWeight

/-! A proper coefficient and the variables erased from
its address have exactly the weight available in the
output slot. The remaining contributions vanish. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open ArrayLift (IntForm)
variable {d l : ℕ} {w : Fin d → ℕ} {f g : Vec d → Vec d → ℝ}


lemma poly_read (v : Vec (dim k r)) (a : Faces k r 1) :
    ((pack k r).symm v).poly a.val = v (key (k:=k) (r:=r) (.inr a)) :=
  unpack_key v (.inr a)

lemma poly_formula (a : Address k r) :
    Formula (grade k r) (blanks a) (fun x _ => ((pack k r).symm x).poly a) := by
  by_cases h : 1 ≤ blanks a
  · let u : Faces k r 1 := ⟨a,h⟩
    have he (v : Vec (dim k r)) :
        ((pack k r).symm v).poly a = v (key (k:=k) (r:=r) (.inr u)) := poly_read v u
    simp only [he]
    have hw := Formula.fst (w:=grade k r) (key (k:=k) (r:=r) (.inr u))
    rw [grade_key] at hw
    exact hw
  have he (v : Vec (dim k r)) : ((pack k r).symm v).poly a = 0 :=
    ((pack k r).symm v).valid a (by omega)
  simp only [he]
  exact Formula.zero

lemma summand_formula (a b : Address k r) :
    Formula (grade k r) (blanks b) (fun x y =>
      ((pack k r).symm x).poly a * entry ((pack k r).symm y).base a b) := by
  by_cases h : Erases a b
  · rw [← h.balance]
    exact (poly_formula a).mul (entry_formula a b)
  have he (t : Shifts k r) : entry t a b = 0 := by
    by_contra hn
    exact h (entry_erases hn)
  simp only [he,mul_zero]
  exact Formula.zero

theorem shifted_formula (b : Address k r) :
    Formula (grade k r) (blanks b) (fun x y =>
      shift ((pack k r).symm y).base ((pack k r).symm x).poly b) :=
  Formula.sum univ (fun a x y =>
    ((pack k r).symm x).poly a * entry ((pack k r).symm y).base a b)
      (fun a _ => summand_formula a b)

#print axioms poly_read
#print axioms poly_formula
#print axioms summand_formula
#print axioms shifted_formula

end Cyclic.Orders.Joint.Shear
end
