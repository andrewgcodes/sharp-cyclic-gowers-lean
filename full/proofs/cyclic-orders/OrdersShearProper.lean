import OrdersShearErase

/-! The full multilinear terms do not change under
translation. Thus a first difference lies in the proper
coefficient space, which is itself translation invariant. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
variable {a b : Address k r} {t : Shifts k r} {P Q : Coefficients k r}


def Proper (P : Coefficients k r) := ∀ a, blanks a = 0 → P a = 0

theorem shift_full (t : Shifts k r) (P : Coefficients k r) (hb : blanks b = 0) :
    shift t P b = P b := by
  rw [shift,sum_eq_single_of_mem b (mem_univ _)]
  · rw [entry_self,mul_one]
  intro a _ ha
  have h : entry t a b = 0 := by
    by_contra hn
    have := entry_lt hn ha
    omega
  rw [h,mul_zero]

theorem shift_difference (t : Shifts k r) (P : Coefficients k r) :
    Proper (shift t P - P) := by
  intro a ha
  rw [Pi.sub_apply,shift_full t P ha,sub_self]

lemma Proper.shifted (h : Proper P) (t : Shifts k r) : Proper (shift t P) :=
  fun a ha => (shift_full t P ha).trans (h a ha)

lemma Proper.sum (hp : Proper P) (hq : Proper Q) : Proper (P+Q) := by
  intro a ha
  rw [Pi.add_apply,hp a ha,hq a ha,add_zero]

lemma Proper.negate (hp : Proper P) : Proper (-P) := by
  intro a ha
  rw [Pi.neg_apply,hp a ha,neg_zero]

theorem Proper.ext {P Q : Coefficients k r} (hp : Proper P) (hq : Proper Q)
    (he : ∀ a : Faces k r 1, P a.val = Q a.val) : P = Q := by
  funext a
  by_cases ha : 1 ≤ blanks a
  · exact he ⟨a,ha⟩
  exact (hp a (by omega)).trans (hq a (by omega)).symm

#print axioms shift_full
#print axioms shift_difference
#print axioms Proper.shifted
#print axioms Proper.sum
#print axioms Proper.negate
#print axioms Proper.ext

end Cyclic.Orders.Joint.Shear
end
