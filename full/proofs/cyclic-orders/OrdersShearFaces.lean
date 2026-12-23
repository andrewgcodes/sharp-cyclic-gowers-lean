import OrdersArrayLiftBundle
import OrdersSeedPrime

/-! An address chooses at most one variable from each
slot of a multilinear form. Missing slots give its weight.
Split by whether the first slot is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}


abbrev Address (k r : ℕ) := Fin k → Option (Fin r)

def blanks (a : Address k r) : ℕ := ∑ j, if a j = none then 1 else 0

abbrev Faces (k r i : ℕ) := {a : Address k r // i ≤ blanks a}

lemma blanks_le (a : Address k r) : blanks a ≤ k := by
  have ht (j : Fin k) : (if a j = none then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
  simpa only [blanks,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
    (sum_le_sum (s:=univ) (fun j _ => ht j))

lemma blanks_tail (a : Address (k+1) r) :
    blanks a = (if a 0 = none then 1 else 0) + blanks (Fin.tail a) := by
  rw [blanks,Fin.sum_univ_succ]
  rfl

def adjoin : Faces k r i ⊕ (Fin r × Faces k r (i+1)) → Faces (k+1) r (i+1)
  | .inl a => ⟨Fin.cons none a.val,by
      rw [blanks_tail,Fin.cons_zero,Fin.tail_cons,if_pos rfl]
      have := a.property
      omega⟩
  | .inr (x,a) => ⟨Fin.cons (some x) a.val,by
      simpa only [blanks_tail,Fin.cons_zero,Fin.tail_cons,reduceCtorEq,if_false,zero_add]
        using a.property⟩

theorem adjoin_onto :
    Function.Surjective (adjoin (k:=k) (r:=r) (i:=i)) := by
  rintro ⟨a,ha⟩
  rw [blanks_tail] at ha
  cases h : a 0 with
  | none =>
    rw [if_pos h] at ha
    refine ⟨.inl ⟨Fin.tail a,by omega⟩,Subtype.ext ?_⟩
    change Fin.cons none (Fin.tail a) = a
    rw [← h,Fin.cons_self_tail]
  | some x =>
    rw [if_neg (by rw [h]; simp),zero_add] at ha
    refine ⟨.inr (x,⟨Fin.tail a,ha⟩),Subtype.ext ?_⟩
    change Fin.cons (some x) (Fin.tail a) = a
    rw [← h,Fin.cons_self_tail]

theorem faces_step (k r i : ℕ) :
    Fintype.card (Faces (k+1) r (i+1)) ≤
      Fintype.card (Faces k r i) + r * Fintype.card (Faces k r (i+1)) := by
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_surjective _ (adjoin_onto (k:=k) (r:=r) (i:=i))

#print axioms blanks_le
#print axioms blanks_tail
#print axioms adjoin_onto
#print axioms faces_step

end Cyclic.Orders.Joint.Shear
end
