import OrdersTestTurns
import OrdersCapacityExtract

/-! A padded walk is a signed word with a chosen padding
coordinate. The same coefficients read its graph point
and its unwrapped phase. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
open Menu (eval cost)
variable [Fintype I] {V : Type} [AddCommGroup V]

def atom (i : I) : I → ℤ := Pi.single i 1

lemma atom_cost (i : I) : cost (atom i) = 1 := by
  simp [atom,cost,Pi.single_apply,apply_ite Int.natAbs]

lemma atom_eval (f : I → V) (i : I) : eval f (atom i) = f i := by
  simp [atom,eval,Pi.single_apply,ite_smul]

def word (z : W → I) (x : Walk W I n) :=
  atom (z x.1) + ∑ i, atom (x.2 i)

lemma cost_add (a b : I → ℤ) : cost (a+b) ≤ cost a + cost b := by
  rw [cost,cost,cost,← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le _ _

lemma cost_sub (a b : I → ℤ) : cost (a-b) ≤ cost a + cost b := by
  rw [cost,cost,cost,← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_sub_le _ _

omit [Fintype W] in
lemma word_cost (z : W → I) (x : Walk W I n) : cost (word z x) ≤ n+1 := by
  have h := Capacity.cost_sum (fun i => atom (x.2 i)) (fun _ => (atom_cost _).le)
  rw [Fintype.card_fin,mul_one] at h
  exact (cost_add _ _).trans ((Nat.add_le_add (atom_cost _).le h).trans_eq (add_comm 1 n))

omit [Fintype W] in
lemma word_read (z : W → I) (f : I → V) (x : Walk W I n) :
    eval f (word z x) = f (z x.1) + ∑ i, f (x.2 i) := by
  have h : ∀ a b : I → ℤ, eval f (a+b) = eval f a+eval f b :=
    fun _ _ => by simp only [eval,Pi.add_apply,add_smul,sum_add_distrib]
  rw [word,h,Capacity.eval_sum]
  simp only [atom_eval]

omit [Fintype W] in
lemma pair_read (z : W → I) (f : I → V) (x y : Walk W I n) :
    eval f (word z x - word z y) =
      (f (z x.1) + ∑ i, f (x.2 i)) - (f (z y.1) + ∑ i, f (y.2 i)) := by
  rw [show ∀ a b : I → ℤ, eval f (a-b) = eval f a-eval f b from
    fun _ _ => by simp only [eval,Pi.sub_apply,sub_smul,sum_sub_distrib],word_read,word_read]

#print axioms pair_read
end Cyclic.Orders.Joint.Test
end
