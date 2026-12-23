import OrdersPromoteUpperDefs

/-! Splitting in a free direction descends to an ordinary split of
the projected cube, including the shift of the second child's base. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Upper
open Finset Moments Cube
open scoped Classical
set_option autoImplicit false
variable {k j D E : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {η ε : ℝ} {B : Balls V} {a : Word k → Params k H → V}

lemma proj_grow (u : Word k) (hu : u.card = j) (i : Fin (k-j)) (c : Params k H) (b : H) :
    upperProj u hu (grow (free u hu i) c b) = grow i (upperProj u hu c) b := by
  apply Prod.ext
  · funext l
    simp [upperProj,baseProj,upper,grow,pin]
  simp only [upperProj,baseProj,upper,grow,slot_eq,Pi.add_apply,sum_add_distrib,sum_pin,
    if_neg (free_notMem u hu i),add_zero]

lemma proj_tail (u : Word k) (hu : u.card = j) (i : Fin (k-j)) (c : Params k H) (b : H) :
    upperProj u hu (tail (free u hu i) c b) = tail i (upperProj u hu c) b := by
  apply Prod.ext
  · funext l
    by_cases hl : l = i
    · subst l; simp [upperProj,baseProj,upper,tail]
    simp [upperProj,baseProj,upper,tail,hl]
  simp only [upperProj,baseProj,upper,tail,slot_eq,Moments.sum_update,
    Function.comp_apply,if_neg (free_notMem u hu i),add_zero]
  abel

variable [Fintype H]

lemma pr_proj_test (u : Word k) (hu : u.card = j) (P : Params (k-j) H × H → Prop) :
    pr (fun z : Params k H × H => P (upperProj u hu z.1,z.2)) = pr P := by
  rw [pr_pair_rev (fun c b => P (upperProj u hu c,b)),pr_pair_rev (fun c b => P (c,b))]
  exact congrArg (Law.unif H).avg (funext fun b => pr_upperProj u hu (fun c => P (c,b)))

lemma split_bound (ha : MetricLaws B D a j η) (u : Word k) (hu : u.card = j)
    {R : Params (k-j) H → V}
    (hr : pr (fun c => ¬B.near E (a u c - R (upperProj u hu c))) ≤ ε)
    (i : Fin (k-j)) :
    pr (fun z : Params (k-j) H × H =>
      ¬B.near (D+E+E+E) (R (grow i z.1 z.2) - R z.1 - R (tail i z.1 z.2))) ≤ η+ε+ε+ε := by
  rw [← pr_proj_test u hu]
  let P := fun c => ¬B.near E (a u c - R (upperProj u hu c))
  let l := free u hu i
  have h₁ := (pr_grow l P).le.trans hr
  have h₂ := (pr_pad P H).le.trans hr
  have h₃ := (pr_tail l P).le.trans hr
  have h := (union_bound _ _).trans (add_le_add (ha.split l) h₁)
  refine combine ((union_bound _ _).trans (add_le_add h h₂)) h₃ ?_
  rintro ⟨c,b⟩ he ht
  obtain ⟨he',hc⟩ := not_or.mp he
  obtain ⟨hh,hg⟩ := not_or.mp he'
  simp only [not_not,P,l,proj_grow,proj_tail] at hh hg hc ht ⊢
  have hd := hh u hu.le
  rw [TestEq,if_neg (free_notMem u hu i)] at hd
  convert B.triangle (B.triangle (B.minus hd hg) hc) ht using 1
  abel

#print axioms split_bound
end Cyclic.Orders.Agreement.Upper
end
