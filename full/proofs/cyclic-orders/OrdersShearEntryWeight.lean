import OrdersShearFormula

/-! The coefficient of each elementary translation
contributes at most one to the weight. Multiplication over
slots counts precisely the indices at which the address changes. -/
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


lemma base_read (v : Vec (dim k r)) (j : Fin k) (i : Fin r) :
    ((pack k r).symm v).base j i = v (key (k:=k) (r:=r) (.inl (j,i))) :=
  unpack_key v (.inl (j,i))

lemma piece_formula (j : Fin k) (a b : Option (Fin r)) :
    Formula (grade k r) (if b ≠ a then 1 else 0)
      (fun _ y => piece (((pack k r).symm y).base j) a b) := by
  cases a with
  | none =>
    cases b
    · exact Formula.one
    exact Formula.zero
  | some i =>
    cases b with
    | none =>
      have h := Formula.snd (w:=grade k r) (key (k:=k) (r:=r) (.inl (j,i)))
      rw [grade_key] at h
      simp only [piece,base_read,ne_eq,reduceCtorEq,not_false_eq_true,if_true]
      exact h
    | some l =>
      by_cases he : i = l
      · simp only [piece,if_pos he]
        exact Formula.one
      simp only [piece,if_neg he]
      exact Formula.zero

theorem entry_formula (a b : Address k r) :
    Formula (grade k r) (removed a b).card
      (fun _ y => entry ((pack k r).symm y).base a b) := by
  have hc : (removed a b).card = ∑ j, if b j ≠ a j then 1 else (0:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [hc]
  exact Formula.prod univ (fun j => if b j ≠ a j then 1 else 0)
    (fun j _ y => piece (((pack k r).symm y).base j) (a j) (b j))
    (fun j _ => piece_formula j _ _)

#print axioms base_read
#print axioms piece_formula
#print axioms entry_formula

end Cyclic.Orders.Joint.Shear
end
