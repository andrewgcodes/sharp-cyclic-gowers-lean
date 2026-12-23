import OrdersShearAxisLaw

/-! An elementary translation of one variable fixes all
other slots. It can contribute off the original monomial
only by deleting its own occurrence. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {a b : Address k r} {u : Fin k × Fin r} {t : ℝ}


def eraseAt (a : Address k r) (j : Fin k) : Address k r := Function.update a j none

lemma erased_self (a : Address k r) (j : Fin k) : eraseAt a j j = none :=
  Function.update_self _ _ _

lemma erased_other (a : Address k r) {j l : Fin k} (h : l ≠ j) :
    eraseAt a j l = a l := Function.update_of_ne h _ _

lemma erased_ne (ha : a u.1 = some u.2) : eraseAt a u.1 ≠ a := by
  intro he
  have hh := erased_self a u.1
  rw [he,ha] at hh
  contradiction

lemma travel_other (u : Fin k × Fin r) (t : ℝ) {l : Fin k} (h : l ≠ u.1) :
    travel u t l = 0 := by
  funext i
  exact if_neg (fun he => h (congrArg Prod.fst he))

lemma entry_fixed (he : entry (travel u t) a b ≠ 0) {l : Fin k} (h : l ≠ u.1) :
    a l = b l := by
  by_contra hn
  apply he
  unfold entry
  exact prod_eq_zero (mem_univ l) (by rw [travel_other _ _ h,piece_zero,if_neg hn])

theorem only_deletion (he : entry (travel u t) a b ≠ 0) (hn : b ≠ a) :
    a u.1 = some u.2 ∧ b = eraseAt a u.1 := by
  have hd : b u.1 ≠ a u.1 := by
    intro h
    apply hn
    funext l
    by_cases hl : l = u.1
    · subst l; exact h
    exact (entry_fixed he hl).symm
  have hb := (entry_erases he u.1).resolve_right hd
  have hp : piece (travel u t u.1) (a u.1) (b u.1) ≠ 0 :=
    fun hh => he (prod_eq_zero (mem_univ u.1) hh)
  rw [hb] at hp
  constructor
  · cases ha : a u.1 with
    | none => exact (hd (hb.trans ha.symm)).elim
    | some i =>
      rw [ha,piece,travel] at hp
      have hi : (u.1,i) = u := by_contra fun hh => hp (if_neg hh)
      exact congrArg some (congrArg Prod.snd hi)
  funext l
  by_cases hl : l = u.1
  · subst l; rw [erased_self,hb]
  rw [erased_other _ hl,entry_fixed he hl]

#print axioms erased_self
#print axioms erased_other
#print axioms erased_ne
#print axioms travel_other
#print axioms entry_fixed
#print axioms only_deletion

end Cyclic.Orders.Joint.Shear
end
