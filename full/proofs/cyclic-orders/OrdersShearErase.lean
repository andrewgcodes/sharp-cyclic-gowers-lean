import OrdersShearShift

/-! A nonzero translation entry can only erase variables.
Its weight gain is exactly the number of slots at which
the target differs from the source. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
variable {a b : Address k r} {t : Shifts k r} {P Q : Coefficients k r}


def Erases (a b : Address k r) := ∀ j, b j = none ∨ b j = a j

def removed (a b : Address k r) := univ.filter (fun j => b j ≠ a j)

lemma piece_shape {u : Fin r → ℝ} {x y : Option (Fin r)} (h : piece u x y ≠ 0) :
    y = none ∨ y = x := by
  cases y with
  | none => exact Or.inl rfl
  | some y =>
    cases x with
    | none => exact (h rfl).elim
    | some x =>
      have he : x = y := by
        by_contra hh
        exact h (if_neg hh)
      exact Or.inr (congrArg some he.symm)

theorem entry_erases (h : entry t a b ≠ 0) : Erases a b := by
  intro j
  exact piece_shape (u:=t j) (fun he => h (prod_eq_zero (mem_univ j) he))

lemma Erases.balance (h : Erases a b) :
    blanks a + (removed a b).card = blanks b := by
  have he : (removed a b).card = ∑ j, if b j ≠ a j then (1:ℕ) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [blanks,he,← sum_add_distrib,blanks]
  refine sum_congr rfl fun j _ => ?_
  rcases h j with hj|hj
  · by_cases ha : a j = none <;> simp [hj,ha,eq_comm]
  simp [hj]

theorem Erases.strict (h : Erases a b) (hne : a ≠ b) : blanks a < blanks b := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hp : 0 < (removed a b).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Ne.symm hj⟩⟩
  rw [← h.balance]
  omega

theorem entry_lt (h : entry t a b ≠ 0) (hne : a ≠ b) : blanks a < blanks b :=
  (entry_erases h).strict hne

#print axioms piece_shape
#print axioms entry_erases
#print axioms Erases.balance
#print axioms Erases.strict
#print axioms entry_lt

end Cyclic.Orders.Joint.Shear
end
