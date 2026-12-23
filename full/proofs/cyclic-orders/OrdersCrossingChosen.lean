import OrdersCrossingEliminate

/-! A private index that may depend on the entire tail
is a coefficient vector of absolute mass one. The table
of public entries itself does not use this index. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {I : Type} [Fintype I]


def pick (a i : I) : ℂ := if i = a then 1 else 0

lemma pick_budget (a : I) : budget (pick a) := by
  unfold budget
  rw [sum_eq_single_of_mem a (mem_univ _) (fun i _ hi => by simp [pick,hi])]
  simp [pick]

lemma pick_sum (a : I) (P : I → ℂ) : (∑ i, pick a i * P i) = P a := by
  rw [sum_eq_single_of_mem a (mem_univ _) (fun i _ hi => by simp [pick,hi])]
  simp [pick]

def chosenList (P : I → X p (r+1) → ℂ) (hb : ∀ i, Bdd (P i)) (a : X p r → I) :
    TestList p r I where
  table w i x := P i (Fin.cons x w)
  coeff w := pick (a w)
  unit _ i _ := hb i _
  mass w := pick_budget (a w)

omit [Fact (Nat.Prime p)] in
lemma chosen_entry (P : I → X p (r+1) → ℂ) (hb : ∀ i, Bdd (P i)) (a : X p r → I) :
    (chosenList P hb a).entry = fun v i => P i v := by
  funext v i
  simp only [TestList.entry,chosenList,Fin.cons_self_tail]

omit [Fact (Nat.Prime p)] in
lemma chosen_value (P : I → X p (r+1) → ℂ) (hb : ∀ i, Bdd (P i)) (a : X p r → I) :
    (chosenList P hb a).test = fun v => P (a (Fin.tail v)) v := by
  funext v
  change (∑ i, pick (a (Fin.tail v)) i * P i (Fin.cons (v 0) (Fin.tail v))) = _
  rw [Fin.cons_self_tail,pick_sum]

#print axioms pick_budget
#print axioms pick_sum
#print axioms chosen_entry
#print axioms chosen_value

end Cyclic.Orders.Joint.Crossing
end
