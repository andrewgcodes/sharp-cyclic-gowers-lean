import OrdersPromoteAnchor

/-! Concentrating the signed predictions on every prescribed cube. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Repair
open Cube Finset Moments
open scoped Classical
set_option autoImplicit false
variable {k D E : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {η δ ε : ℝ} (B : Balls V) {r W R : Params k H → V}

lemma predict_step (c : Params k H) (t : Steps k H) (i : Fin k) (b : H)
    (h : ∀ u, ¬row_error B E r (slot u c) (fun z => W (z,slot u c)) i
      (t - Moments.mask u c.1) b) :
    B.near (volumeN k*E) (predict univ W c (t + pin i b) - predict univ W c t) := by
  let g := fun u => r (tail i (move u c t) b)
  have hz : signed univ g = 0 := by
    rw [← insert_erase (mem_univ i),signed_insert (notMem_erase _ _)]
    refine sub_eq_zero.mpr (signed_congr fun u hu => ?_)
    have he : i ∉ u := fun hi => notMem_erase i _ (hu hi)
    simp only [g,tail_move_insert he]
  rw [predict,predict,← signed_sub,← sub_zero (signed _ _),← hz,← signed_sub]
  apply signed_near
  intro u
  have hu := h u
  simp only [row_error,not_not] at hu
  simpa only [g,move,show t + pin i b - Moments.mask u c.1 =
    t - Moments.mask u c.1 + pin i b by abel] using hu

variable [Fintype H]

lemma predict_one (hw : Rows B E r W δ) (c : Params k H) (i : Fin k) :
    pr (fun z : Steps k H × H => ¬B.near (volumeN k*E)
      (predict univ W c (z.1 + pin i z.2) - predict univ W c z.1)) ≤ volume k * δ := by
  let P := fun u : Word k => row_bad B E r (slot u c) (fun z => W (z,slot u c))
  have ha (u : Word k) :
      pr (fun z : Steps k H × H => P u (z.1 - Moments.mask u c.1,z.2)) ≤ δ := by
    refine (pr_congr ?_).le.trans ((pr_shift_sub (P u) (Moments.mask u c.1,0)).le.trans
      (hw (slot u c)))
    rintro ⟨t,b⟩
    simp only [Prod.mk_sub_mk,sub_zero]
  rw [← size_word]
  refine (pr_mono ?_).trans (pr_union_bound ha)
  intro z hz
  by_contra! he
  exact hz (predict_step B (r := r) c z.1 i z.2 (fun u hu => he u ⟨i,hu⟩))

lemma predict_split
    (hr : ∀ c, pr (fun t => ¬B.near D (predict univ W c t - R c)) ≤ 1/4) :
    AllSplit B (D+D+D) R := by
  intro i c b
  have ht := (pr_shift_sub (fun t => ¬B.near D (predict univ W (tail i c b) t -
    R (tail i c b))) (pin i (c.1 i))).le.trans (hr _)
  obtain ⟨t,h₁,h₂,h₃⟩ := union3 (hr (grow i c b)) (hr c) ht (by norm_num)
  simp only [not_not] at h₁ h₂ h₃
  rw [predict_grow,if_pos (mem_univ _)] at h₁
  convert B.triangle (B.triangle (B.symm h₁) h₂) h₃ using 1
  unfold defect
  abel

lemma compare (hη : 0 ≤ η) (hr : MostlySplit B D r η)
    (hw : pr (fun c => W c ≠ r c) ≤ ε) :
    pr (fun z : Params k H × Steps k H =>
      ¬B.near (splits k D) (predict univ W z.1 z.2 - r z.1)) ≤ volume k*ε + volume k*η := by
  have h (u : Word k) := (pr_move u (fun c => W c ≠ r c)).le.trans hw
  have ha := pr_union_bound h
  rw [size_word] at ha
  refine combine ha (predict_near B hη hr) ?_
  intro z hz hu
  push Not at hz hu ⊢
  have he : predict univ W z.1 z.2 = predict univ r z.1 z.2 :=
    signed_congr (fun u _ => hz u)
  rwa [he]

def roundCost (k : ℕ) := k * (volumeN k * volumeN k)
def splitCost (k : ℕ) := roundCost k + roundCost k + roundCost k
def matchCost (k : ℕ) := roundCost k + (volumeN k - 1)

theorem round (hη : 0 ≤ η) (hr : MostlySplit B D r η)
    (hs : k * (volume k * η) ≤ threshold k) :
    ∃ R : Params k H → V, AllSplit B (splitCost k * D) R ∧
      pr (fun c => ¬B.near (matchCost k * D) (R c - r c)) ≤ repairCost k * η ∧
      ∀ c, ShortSum (Set.range r) (volumeN k * volumeN k) (R c) := by
  obtain ⟨W,hw,hwr,hws⟩ := anchor B hη (threshold_pos k) hr hs
  choose t ht using fun c => center B (f := predict univ W c) (predict_one B hw c)
  let R := fun c => predict univ W c (t c)
  have hm (c) : pr (fun u => ¬B.near (roundCost k*D) (predict univ W c u - R c)) ≤ 1/4 := by
    unfold roundCost
    rw [mul_assoc,mul_assoc]
    exact (ht c).trans (threshold_small k)
  refine ⟨R,?_,?_,fun c => predict_short hws c (t c)⟩
  · rw [splitCost,add_mul,add_mul]
    exact predict_split B hm
  rw [matchCost,add_mul]
  refine (loss B hm (compare B hη hr hwr)).trans_eq ?_
  unfold repairCost
  ring

#print axioms round
end Cyclic.Orders.Agreement.Repair
end
