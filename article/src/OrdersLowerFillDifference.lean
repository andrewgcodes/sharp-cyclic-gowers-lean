import OrdersLowerFillLaw

/-! We use the positive-base convention of Orders.alt throughout.
Negating a lower primitive turns an additive defect in its first
argument into the next mixed difference. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n : ℕ} {V : Type} [AddCommGroup V]

def cube (f : L b → V) (x : Args b n) (a : L b) :=
  alt (fun w => f (slot w (x,a)))

lemma cube_neg (f : L b → V) (x : Args b n) (a : L b) :
    cube (-f) x a = -cube f x a := by
  simp only [cube,alt,Pi.neg_apply,smul_neg,sum_neg_distrib]

lemma cube_empty (f : L b → V) (x : Args b 0) (a : L b) : cube f x a = f a := by
  rw [cube,alt,sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [slot]
  intro w _ hw
  exact (hw (Subsingleton.elim _ _)).elim

lemma cube_push (f : L b → V) (x : Args b n) (s a : L b) :
    cube f (push s x) a = cube f x a - cube f x (a+s) := by
  have he : (univ : Word (n+1)) = insert 0 (univ.map (Fin.succEmb n)) := by
    rw [Fin.univ_succ,cons_eq_insert]
    rfl
  unfold cube alt
  rw [← powerset_univ,he,sum_powerset_insert (Gowers.zero_notMem_succ _),
    Gowers.succ_powerset,sum_map,sum_map]
  have em (w : Word n) : (mapEmbedding (Fin.succEmb n)).toEmbedding w = w.map (Fin.succEmb n) := rfl
  simp only [em]
  simp only [slot,push,Gowers.vertex_cons,Gowers.vertex_cons_insert,card_map,
    card_insert_of_notMem (Gowers.zero_notMem_succ _),pow_succ,mul_neg_one,neg_smul,
    sum_neg_distrib,sub_eq_add_neg]

lemma cube_one (f : L b → V) (x : Args b 0) (s : L b) :
    cube f (push s x) 0 = f 0 - f s := by rw [cube_push,cube_empty,cube_empty,zero_add]

lemma cube_delta (f : L b → V) (x : Args b n) (a c : L b) :
    cube (-f) (push a (push c x)) 0 = delta (fun z => cube f (push z x) 0) a c := by
  simp only [cube_neg,delta,cube_push,zero_add]
  abel

lemma cube_rebase (f : L b → V) (x : Args b n) (a c : L b) :
    cube f (push c x) a = cube f (push (a+c) x) 0 - cube f (push a x) 0 := by
  simp only [cube_push,zero_add]
  abel

#print axioms cube_delta
end Cyclic.Orders.Agreement.Primitive
end
