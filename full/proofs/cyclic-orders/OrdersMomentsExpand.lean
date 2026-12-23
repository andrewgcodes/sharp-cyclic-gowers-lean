import OrdersMomentsSampling

/-! Expand any subset of the split tests. The subtracted child is based at
the original upper endpoint. The random increment at that axis is recycled
by swapping it with the original step. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A]

def expand (s d : Word k) (r : Params k H → A) (c : Params k H) (t : Steps k H) :=
  predict (s ∩ d) r c (c.1 + mask d t)

lemma mask_update {i : Fin k} {d : Word k} (hi : i ∉ d) (t : Steps k H) (a : H) :
    mask d (Function.update t i a) = mask d t := by
  ext j
  by_cases hj : j = i <;> simp [mask,hj,hi]

lemma expand_insert (s : Word k) {i : Fin k} {d : Word k} (hi : i ∉ d)
    (r : Params k H → A) (c : Params k H) (t : Steps k H) :
    expand s (insert i d) r c t = expand s d r (grow i c (t i)) t -
      if i ∈ s then expand s d r (tail i c (t i)) (Function.update t i (c.1 i)) else 0 := by
  have h₁ : predict (s ∩ d) r c (c.1 + mask (insert i d) t) =
      expand s d r (grow i c (t i)) t := by
    rw [expand,mask_insert hi,show c.1 + (mask d t + pin i (t i)) =
      (grow i c (t i)).1 + mask d t by dsimp [grow]; abel]
    apply predict_congr
    · rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ (mem_inter.mp hj).2)
    simp [grow,pin_ne hji]
  by_cases him : i ∈ s
  · have h : s ∩ insert i d = insert i (s ∩ d) := by
      ext j
      by_cases e : j = i <;> simp [e,him]
    rw [if_pos him,expand,h,predict_insert (by simp [hi]),h₁]
    congr 1
    rw [expand,mask_update hi,mask_insert hi,show
      c.1 + (mask d t + pin i (t i)) - pin i (c.1 i) =
      (tail i c (t i)).1 + mask d t by
        simp only [tail,step_update,show pin i (t i - c.1 i) =
          pin i (t i) - pin i (c.1 i) by
            ext j; by_cases e : j = i <;> simp [pin,e]]
        abel]
    apply predict_congr
    · rfl
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ (mem_inter.mp hj).2)
    simp [tail,hji]
  · have h : s ∩ insert i d = s ∩ d := by
      ext j
      by_cases e : j = i <;> simp [e,him]
    rw [if_neg him,sub_zero,expand,h,h₁]

variable [Fintype H]

lemma pr_grow_t (i : Fin k) (P : Params k H × Steps k H → Prop) :
    pr (fun z : Params k H × Steps k H => P (grow i z.1 (z.2 i),z.2)) = pr P := by
  apply pr_hom (fun z : Params k H × Steps k H => (grow i z.1 (z.2 i),z.2))
    (fun _ _ => Prod.ext (grow_add _ _ _ _ _) rfl)
  rintro ⟨⟨h,x⟩,t⟩
  exact ⟨((h-pin i (t i),x),t),by simp [grow]⟩

lemma pr_tail_t (i : Fin k) (P : Params k H × Steps k H → Prop) :
    pr (fun z : Params k H × Steps k H =>
      P (tail i z.1 (z.2 i),Function.update z.2 i (z.1.1 i))) = pr P := by
  apply pr_hom (fun z : Params k H × Steps k H =>
    (tail i z.1 (z.2 i),Function.update z.2 i (z.1.1 i)))
    (fun _ _ => Prod.ext (tail_add _ _ _ _ _) (update_add _ _ _ _ _))
  rintro ⟨⟨h,x⟩,t⟩
  exact ⟨((Function.update h i (t i),x-t i),Function.update t i (h i)),by simp [tail]⟩

lemma pr_at (i : Fin k) (P : Params k H × H → Prop) :
    pr (fun z : Params k H × Steps k H => P (z.1,z.2 i)) = pr P := by
  apply pr_hom (fun z : Params k H × Steps k H => (z.1,z.2 i)) (fun _ _ => rfl)
  exact fun z => ⟨(z.1,fun _ => z.2),rfl⟩

lemma expand_bound {s : Word k} {r : Params k H → A} {η : ℝ} (hr : Approx s r η)
    (d : Word k) :
    pr (fun z : Params k H × Steps k H => expand s d r z.1 z.2 ≠ r z.1) ≤
      (2^d.card - 1)*η := by
  induction d using Finset.induction_on with
  | empty =>
    simp [Gowers.pr_expect,expand,predict,signed,move,slot_eq,
      show ∀ t : Steps k H, mask ∅ t = 0 by intro t; ext; simp [mask]]
  | @insert i d hi ih =>
    let P := fun z : Params k H × Steps k H => expand s d r z.1 z.2 ≠ r z.1
    let T := fun z : Params k H × H => ¬Split s r i z.1 z.2
    have h₁ := (pr_grow_t i P).le.trans ih
    have h₂ := (pr_tail_t i P).le.trans ih
    have h₃ := (pr_at i T).le.trans (hr i)
    have h := (union_bound _ _).trans (add_le_add h₁ h₂)
    rw [card_insert_of_notMem hi,pow_succ,show ((2:ℝ)^d.card * 2 - 1)*η =
      ((2^d.card - 1)*η + (2^d.card - 1)*η) + η by ring]
    refine combine h h₃ ?_
    rintro ⟨c,t⟩ h₁₂ ht
    obtain ⟨hx,hy⟩ := not_or.mp h₁₂
    simp only [P,T,not_not,ne_eq,Split] at hx hy ht ⊢
    rw [expand_insert s hi,hx,hy,ht,add_sub_cancel_right]

def volume (k : ℕ) : ℝ := 2^k

lemma volume_pos (k : ℕ) : 0 < volume k := by unfold volume; positivity

lemma size_word (k : ℕ) : Counting.size (Word k) = volume k := by
  simp [Counting.size,Word,volume]

lemma predict_bound {s : Word k} {r : Params k H → A} {η : ℝ} (hη : 0 ≤ η)
    (hr : Approx s r η) :
    pr (fun z : Params k H × Steps k H => predict s r z.1 z.2 ≠ r z.1) ≤ volume k * η := by
  let P := fun z : Params k H × Steps k H => predict s r z.1 z.2 ≠ r z.1
  have he : pr (fun z : Params k H × Steps k H => P (z.1,z.1.1+z.2)) = pr P := by
    apply pr_hom (fun z : Params k H × Steps k H => (z.1,z.1.1+z.2))
    · exact fun a b => Prod.ext rfl (by simp only [Prod.fst_add,Prod.snd_add]; abel)
    · exact fun z => ⟨(z.1,z.2-z.1.1),by simp⟩
  have hu := expand_bound hr univ
  simp only [expand,inter_univ,card_univ,Fintype.card_fin,
    show ∀ t : Steps k H, mask univ t = t by intro t; ext; simp [mask]] at hu
  exact he.ge.trans (hu.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hη))

end Cyclic.Orders.Moments
end
