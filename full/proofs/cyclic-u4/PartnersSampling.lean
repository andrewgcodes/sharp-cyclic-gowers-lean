import NetworkCompareDefs

/-! The experiment for removing a partner, and the final total slice. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false

variable {I J H : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [AddCommGroup H] [Fintype H]

lemma uniform_product :
    (Law.unif I).prod (Law.unif J) = Law.unif (I × J) := by
  ext ⟨i,j⟩
  rw [Law.prod_mass]
  simp [Law.unif, Fintype.card_prod,mul_comm]

lemma reparam (e : I ≃ J) (P : J → Prop) :
    pr (fun z => P (e z)) = pr P := by
  rw [pr_num,pr_num,num_sum,num_sum,show size I = size J from
    congrArg Nat.cast (Fintype.card_congr e)]
  exact congrArg (fun v => v/size J)
    (Equiv.sum_comp e (fun x => if P x then (1:ℝ) else 0))

lemma select_first (P : I → J → Prop) :
    ∃ i, pr (fun t : I × J => P t.1 t.2) ≤ pr (P i) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => pr (P i)) univ_nonempty
  rw [pr_pair]
  exact ⟨i,Law.avg_of_le _ (fun j _ => hi j (mem_univ _))⟩

lemma collision (P : I → J → Prop) :
    pr (fun z : I × J => P z.1 z.2)^2 ≤
      pr (fun z : I × J × J => P z.1 z.2.1 ∧ P z.1 z.2.2) := by
  rw [pr_pair P,pr_pair (fun i (u : J × J) => P i u.1 ∧ P i u.2)]
  refine (Law.avg_sq _ _).trans_eq ?_
  apply Law.avg_congr
  intro i _
  rw [pr_num,pr_num,num_prod,size_prod,div_pow,sq,sq]

/-- The first index is independent of all three partner labels. -/
def both (E : Triple H → Prop) (z : H × Triple H) : Prop :=
  E (z.1,z.2.1,z.2.2.1) ∧ E (z.1,z.2.2.2,z.2.1+z.2.2.1-z.2.2.2)

lemma both_mass (E : Triple H → Prop) : pr E ^ 2 ≤ pr (both E) := by
  let e : (H × H) × H ≃ Triple H :=
    { toFun := fun x => (x.1.1,x.2,x.1.2 - x.2)
      invFun := fun y => ((y.1,y.2.2 + y.2.1),y.2.1)
      left_inv := by rintro ⟨⟨a,l⟩,b⟩; simp
      right_inv := by rintro ⟨a,b,c⟩; simp }
  let f : (H × H) × H × H ≃ H × Triple H :=
    { toFun := fun x => (x.1.1,x.2.1,x.1.2 - x.2.1,x.2.2)
      invFun := fun y => ((y.1,y.2.2.1 + y.2.1),y.2.1,y.2.2.2)
      left_inv := by rintro ⟨⟨a,l⟩,b,b'⟩; simp
      right_inv := by rintro ⟨a,b,c,b'⟩; simp }
  rw [← reparam e E,← reparam f (both E)]
  apply (collision (fun (x : H × H) b => E (x.1,b,x.2-b))).trans_eq
  apply pr_congr
  rintro ⟨⟨a,l⟩,b,b'⟩
  simp [both,f]

/-- It is enough to choose one b' for all partner totals at once. -/
lemma freeze (F : H × Triple H → Prop) :
    ∃ w, pr F ≤ pr (fun t : Triple H => F (t.1,t.2.1,t.2.2,w)) := by
  let e : H × Triple H ≃ H × Triple H :=
    { toFun := fun x => (x.2.1,x.2.2.1,x.2.2.2,x.1)
      invFun := fun y => (y.2.2.2,y.1,y.2.1,y.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← pr_equiv e F]
  exact select_first (fun w (t : Triple H) => F (t.1,t.2.1,t.2.2,w))

lemma one_total (E : Triple H → Prop) :
    ∃ s, pr E ≤ pr (fun z : H × H => E (z.1,z.2,s-z.1-z.2)) := by
  let e : Triple H ≃ Triple H :=
    { toFun := fun x => (x.2.1,x.2.2,x.1-x.2.1-x.2.2)
      invFun := fun y => (y.2.2+y.2.1+y.1,y.1,y.2.1)
      left_inv := by rintro ⟨s,a,b⟩; simp
      right_inv := by rintro ⟨a,b,c⟩; simp }
  rw [← pr_equiv e E]
  exact select_first (fun s (z : H × H) => E (z.1,z.2,s-z.1-z.2))

#print axioms both_mass
#print axioms freeze
#print axioms one_total

end Cyclic.Partners
end
