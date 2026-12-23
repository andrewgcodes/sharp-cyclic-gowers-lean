import OrdersMomentsAnchor

/-! Changing one predictor step produces paired increments with opposite
signs. The bounds are for simultaneous equality, with arbitrary target. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A]

lemma tail_move_insert {i : Fin k} {u : Word k} (hi : i ∉ u)
    (c : Params k H) (t : Steps k H) (b : H) :
    tail i (move (insert i u) c t) b = tail i (move u c t) b := by
  apply Prod.ext
  · ext j
    by_cases e : j = i <;> simp [tail,move,e,mask]
  · simp only [tail,move,slot_insert hi,Pi.sub_apply,mask,mem_insert_self,if_true,if_neg hi]
    abel

lemma predict_change {s : Word k} {r W : Params k H → A}
    (c : Params k H) (t : Steps k H) (i : Fin k) (b : H)
    (h : ∀ u : Word k, rowTest s r (slot u c) (fun z => W (z,slot u c)) i
      (t - mask u c.1) b) :
    predict s W c (t + pin i b) = predict s W c t := by
  let g := fun u => if i ∈ s then r (tail i (move u c t) b) else 0
  have he : predict s W c (t + pin i b) - predict s W c t = signed s g := by
    rw [predict,predict,← signed_sub]
    apply signed_congr
    intro u _
    rw [move,show t + pin i b - mask u c.1 = t - mask u c.1 + pin i b by abel]
    have hu := h u
    dsimp only [rowTest] at hu
    rw [hu]
    exact add_sub_cancel_left _ _
  apply sub_eq_zero.mp
  rw [he]
  by_cases hi : i ∈ s
  · generalize hg : g = f
    have hf {u : Word k} (hu : i ∉ u) : f (insert i u) = f u := by
      simp only [← hg,g,tail_move_insert hu]
    rw [← insert_erase hi, signed_insert (notMem_erase _ _)]
    exact sub_eq_zero.mpr (signed_congr fun _ hu =>
      (hf (fun e => notMem_erase i s (hu e))).symm)
  · simp [signed,g,hi]

variable [Fintype H]

lemma change_bound {s : Word k} {r W : Params k H → A} {δ : ℝ}
    (hw : Anchored s r W δ) (c : Params k H) (i : Fin k) :
    pr (fun z : Steps k H × H => predict s W c (z.1 + pin i z.2) ≠ predict s W c z.1) ≤
      volume k * δ := by
  let P := fun u : Word k => fail s r (slot u c) (fun z => W (z,slot u c))
  have ha (u : Word k) :
      pr (fun z : Steps k H × H => P u (z.1 - mask u c.1,z.2)) ≤ δ := by
    refine (pr_congr ?_).le.trans ((pr_shift_sub (P u) (mask u c.1,0)).le.trans (hw.test (slot u c)))
    rintro ⟨t,b⟩
    simp only [Prod.mk_sub_mk,sub_zero]
  rw [← size_word]
  refine (pr_mono ?_).trans (pr_union_bound ha)
  intro z hz
  by_contra! he
  exact hz (predict_change (r := r) c z.1 i z.2 fun u =>
    by_contra fun hu => he u ⟨i,hu⟩)

lemma mask_bound {B : Type} {f : Steps k H → B} {δ : ℝ}
    (h : ∀ i, pr (fun z : Steps k H × H => f (z.1 + pin i z.2) ≠ f z.1) ≤ δ)
    (u : Word k) :
    pr (fun z : Steps k H × Steps k H => f (z.1 + mask u z.2) ≠ f z.1) ≤ u.card * δ := by
  induction u using Finset.induction_on with
  | empty =>
    simp [Gowers.pr_expect,show ∀ t : Steps k H, mask ∅ t = 0 by intro t; ext; simp [mask]]
  | @insert i u hi ih =>
    let p := fun z : Steps k H × Steps k H => (z.1 + mask u z.2,z.2 i)
    have hp (a b) : p (a+b) = p a + p b :=
      Prod.ext (by simp only [p,Prod.fst_add,Prod.snd_add,mask_add]; abel) rfl
    have hs : Function.Surjective p := fun z =>
      ⟨(z.1 - mask u (fun _ => z.2),fun _ => z.2),by simp [p]⟩
    have hf := (pr_hom p hp hs (fun z => f (z.1 + pin i z.2) ≠ f z.1)).le.trans (h i)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine combine ih hf ?_
    intro z hx hy
    simp only [ne_eq,not_not,p,mask_insert hi,← add_assoc] at hx hy ⊢
    exact hy.trans hx

lemma mode {B : Type} {f : Steps k H → B} {δ : ℝ}
    (h : ∀ i, pr (fun z : Steps k H × H => f (z.1 + pin i z.2) ≠ f z.1) ≤ δ) :
    ∃ t, pr (fun u => f u ≠ f t) ≤ k * δ := by
  have hm := mask_bound h univ
  simp only [card_univ,Fintype.card_fin,show ∀ t : Steps k H, mask univ t = t by
    intro t; ext; simp [mask]] at hm
  obtain ⟨t,ht⟩ := choose_slice (fun t u => f (t+u) ≠ f t)
  exact ⟨t,(pr_add (fun u => f u ≠ f t) t).ge.trans (ht.trans hm)⟩

lemma select {s : Word k} {r W : Params k H → A} {δ : ℝ} (hw : Anchored s r W δ) :
    ∃ v : Params k H → Steps k H, ∀ c,
      pr (fun t => predict s W c t ≠ predict s W c (v c)) ≤ k * (volume k * δ) :=
  Classical.skolem.mp (fun c => mode (f := predict s W c) (change_bound hw c))

#print axioms select
end Cyclic.Orders.Moments
end
