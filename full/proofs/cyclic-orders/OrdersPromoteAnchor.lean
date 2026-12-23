import OrdersPromoteExpand

/-! Replace only exceptional rows, by a predictor with a fixed
parameter. Its split error is the prediction error at a uniform cube
even when the base is prescribed. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Repair
open Cube Finset Moments
open scoped Classical
set_option autoImplicit false
variable {k D E : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {η δ : ℝ} (B : Balls V) {r W : Params k H → V}

def row_error (E : ℕ) (r : Params k H → V) (x : H) (w : Steps k H → V)
    (i : Fin k) (h : Steps k H) (b : H) :=
  ¬B.near E (w (h + pin i b) - w h - r (tail i (h,x) b))

def row_bad (E : ℕ) (r : Params k H → V) (x : H) (w : Steps k H → V)
    (z : Steps k H × H) :=
  ∃ i, row_error B E r x w i z.1 z.2

lemma predict_short (h : ∀ c, ShortSum (Set.range r) E (W c))
    (c : Params k H) (t : Steps k H) :
    ShortSum (Set.range r) (volumeN k*E) (predict univ W c t) :=
  signed_near (ShortSum.balls (Set.range r)) (D := E) (fun u => W (move u c t)) fun _ => h _

omit [AddCommGroup H] in
lemma entry_short (r : Params k H → V) (c : Params k H) : ShortSum (Set.range r) 1 (r c) :=
  ShortSum.one ⟨c,rfl⟩

variable [Fintype H]

lemma predict_row (hη : 0 ≤ η) (hr : MostlySplit B D r η) (x : H) :
    ∃ v : Steps k H, pr (row_bad B (volumeN k*D) r x
      (fun h => predict univ r (h,x) v)) ≤ k * (volume k * η) := by
  obtain ⟨v,hv⟩ := choose_slice (fun v => row_bad B (volumeN k*D) r x
    (fun h => predict univ r (h,x) v))
  refine ⟨v,hv.trans ?_⟩
  rw [← size_index k]
  let P := fun z : Params k H × Steps k H =>
    ¬B.near (splits k D) (predict univ r z.1 z.2 - r z.1)
  refine pr_union_bound (P := fun i (z : Steps k H × Steps k H × H) =>
    row_error B (volumeN k*D) r x (fun h => predict univ r (h,x) z.1)
      i z.2.1 z.2.2) ?_
  intro i
  refine (pr_mono ?_).trans ((pr_random_tail i x P).le.trans (predict_near B hη hr))
  rintro ⟨v,h,b⟩ hbad he
  apply hbad
  change B.near _ (predict univ r (grow i (h,x) b) v -
    predict univ r (h,x) v - r (tail i (h,x) b))
  rw [predict_grow,if_pos (mem_univ _),add_sub_cancel_left]
  exact B.mono (Nat.mul_le_mul_right D (Nat.sub_le _ _)) he

lemma mean_bad (hr : MostlySplit B D r η) :
    pr (fun z : H × Steps k H × H =>
      row_bad B (volumeN k*D) r z.1 (fun h => r (h,z.1)) z.2) ≤ k * η := by
  let e : H × Steps k H × H ≃ Params k H × H :=
    ⟨fun z => ((z.2.1,z.1),z.2.2),fun z => (z.1.2,z.1.1,z.2),fun _ => rfl,fun _ => rfl⟩
  rw [← size_index k]
  refine pr_union_bound (P := fun i z => ¬B.near (volumeN k*D) (defect r i (e z).1 (e z).2)) ?_
  intro i
  refine (pr_mono ?_).trans ((pr_iso e (fun z => ¬B.near D (defect r i z.1 z.2))).le.trans (hr i))
  exact fun _ hn h => hn (B.mono (Nat.le_mul_of_pos_left _ (volumeN_pos _)) h)

def Rows (E : ℕ) (r W : Params k H → V) (δ : ℝ) :=
  ∀ x, pr (row_bad B E r x (fun h => W (h,x))) ≤ δ

theorem anchor (hη : 0 ≤ η) (hδ : 0 < δ)
    (hr : MostlySplit B D r η) (hsmall : k * (volume k * η) ≤ δ) :
    ∃ W, Rows B (volumeN k*D) r W δ ∧
      pr (fun c => W c ≠ r c) ≤ k * η / δ ∧
      ∀ c, ShortSum (Set.range r) (volumeN k) (W c) := by
  let test := fun x => row_bad B (volumeN k*D) r x (fun h => r (h,x))
  let bad := fun x => δ < pr (test x)
  have hb : pr bad ≤ k * η / δ := by
    rw [le_div_iff₀ hδ]
    exact (pr_partial bad test (fun _ h => le_of_lt h)).trans (mean_bad B hr)
  choose v hv using predict_row B hη hr
  let W := fun c : Params k H => if bad c.2 then predict univ r c (v c.2) else r c
  refine ⟨W,?_,?_,?_⟩
  · intro x
    by_cases e : bad x
    · simpa only [W,if_pos e] using (hv x).trans hsmall
    simpa only [W,if_neg e] using (le_of_not_gt e : pr (test x) ≤ δ)
  · refine (pr_mono ?_).trans ((pr_second bad (Steps k H)).le.trans hb)
    exact fun _ he => by_contra fun e => he (if_neg e)
  intro c
  unfold W
  split
  · simpa only [mul_one] using predict_short (entry_short r) c (v c.2)
  exact (entry_short r c).mono (volumeN_pos _)

#print axioms anchor
end Cyclic.Orders.Agreement.Repair
end
