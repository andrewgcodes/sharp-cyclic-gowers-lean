import OrdersMomentsVariables

/-! Signed discrepancies are again a list of elementary forms. All
three lists use the original unscaled generator column. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row grow tail)
variable {k e n d L : ℕ} {J H : Type} [Fintype J] [AddCommGroup H]

abbrev Three (J : Type) := Sum J (Sum J J)

def tripleForms (i : Fin k) (p : J → Var k → ℤ) : Three J → Vars k → ℤ :=
  Sum.elim (parentLin i ∘ p) (Sum.elim (firstLin ∘ p) (secondLin i ∘ p))

def tripleRows (a l r : J → Row d) : Three J → Row d :=
  Sum.elim a (Sum.elim (-l) (-r))

omit [Fintype J] in
lemma triple_bound {p : J → Var k → ℤ} {a l r : J → Row d}
    (i : Fin k) (ha : Bounded p a n L) (hl : Bounded p l n L) (hr : Bounded p r n L) :
    Bounded (tripleForms i p) (tripleRows a l r) ((k+2)*n) L := by
  constructor
  · rintro (j|j|j)
    · exact parent_span (ha.1 j) i
    · exact first_span (ha.1 j)
    · exact second_span (ha.1 j) i
  · rintro (j|j|j) m
    · exact ha.2 j _
    · change |-(l j m)| ≤ _
      rw [abs_neg]
      exact hl.2 j _
    · change |-(r j m)| ≤ _
      rw [abs_neg]
      exact hr.2 j _

lemma triple_eval (i : Fin k) (p : J → Var k → ℤ) (a l r : J → Row d)
    (F : Fin d → H → ℝ) (c : Params k H) (b : H) :
    expression (tripleForms i p) (tripleRows a l r) F (splitTuple (c,b)) =
      expression p a F (tuple (grow i c b)) -
      (expression p l F (tuple c) + expression p r F (tuple (tail i c b))) := by
  have h (x : H) (z : Row d) : pairFn (-z) F x = -pairFn z F x :=
    (pairHom _).map_neg _
  simp only [expression,Three,Fintype.sum_sum_type,tripleForms,tripleRows,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply,parent_eval,first_eval,second_eval,Pi.neg_apply,h,sum_neg_distrib]
  abel

lemma triple_series (i : Fin k) (p : J → Var k → ℤ) (a l r : J → Row d) (t : Fin e → Vars k) :
    series (tripleForms i p) (tripleRows a l r) t =
      series (parentLin i ∘ p) a t -
      (series (firstLin ∘ p) l t + series (secondLin i ∘ p) r t) := by
  simp only [series,Three,Fintype.sum_sum_type,tripleForms,tripleRows,Sum.elim_inl,
    Sum.elim_inr,Pi.neg_apply,smul_neg,sum_neg_distrib]
  abel

lemma triple_zero {g : H → ℝ} (i : Fin k) (p : J → Var k → ℤ) (a l r : J → Row d)
    (F : Fin d → H → ℝ) (c : Params k H) (b : H)
    (ha : alt (fun t => g (slot t (grow i c b))) = expression p a F (tuple (grow i c b)))
    (hl : alt (fun t => g (slot t c)) = expression p l F (tuple c))
    (hr : alt (fun t => g (slot t (tail i c b))) = expression p r F (tuple (tail i c b))) :
    expression (tripleForms i p) (tripleRows a l r) F (splitTuple (c,b)) = 0 := by
  rw [triple_eval,← ha,← hl,← hr,sub_eq_zero]
  simpa only [Moments.Split,mem_univ,if_true,Moments.diff,Moments.signed_full] using
    Moments.diff_split univ g i c b

end Reduce
#print axioms Reduce.triple_zero
end Cyclic.Orders.Agreement
end
