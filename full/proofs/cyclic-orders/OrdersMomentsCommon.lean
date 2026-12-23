import OrdersMomentsDescent

/-! Matching the bottom moment forces agreement up to a constant. This
allows one maximal primitive to work for every smaller support. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k m : ℕ} {H J : Type} [AddCommGroup H]

structure Small (k : ℕ) (η : ℝ) : Prop where
  cochain : k * (volume k * η) ≤ threshold k
  compare : volume k * (k * (2 * (descentCost k * η))) ≤ 1/4

def commonCost (k : ℕ) := repairCost k + volume k * (4 * descentCost k)

lemma commonCost_pos (k : ℕ) : 0 < commonCost k :=
  add_pos (repairCost_pos k) (mul_pos (volume_pos k) (mul_pos (by norm_num) (descentCost_pos k)))

variable [Fintype H]

lemma match_bottom {a : Word k → Params k H → J → ℤ} {η : ℝ} (hη : 0 ≤ η)
    (hs : Small k η) {f g : H → J → ℝ}
    (hf : error a f ∅ ≤ descentCost k * η) (hg : error a g ∅ ≤ descentCost k * η) :
    ∃ b, pr (fun x => f x - g x ≠ b) ≤ 4 * descentCost k * η := by
  have h : pr (fun c : Params k H => diff univ (f-g) c ≠ 0) ≤ 2 * (descentCost k * η) := by
    rw [two_mul]
    unfold error at hf hg
    refine combine hf hg ?_
    intro c hx hy
    simp only [ne_eq,not_not,face_empty,diff_sub,sub_eq_zero] at hx hy ⊢
    exact hx.trans hy.symm
  have ht := hs.compare
  have h₁ : k * (2 * (descentCost k * η)) ≤ 1/4 :=
    (le_mul_of_one_le_left (by have := descentCost_pos k; positivity) (volume_one k)).trans ht
  obtain ⟨b,hb⟩ := real_constant h h₁ (ht.trans_lt (by norm_num))
  exact ⟨b,hb.trans_eq (by ring)⟩

lemma face_compare {a : Word k → Params k H → J → ℤ} {f g : H → J → ℝ}
    {b : J → ℝ} {δ ε : ℝ} (h : pr (fun x => f x - g x ≠ b) ≤ δ) (u : Word k)
    (hu : uᶜ.Nonempty) (hg : error a g u ≤ ε) :
    error a f u ≤ ε + volume k * δ := by
  have hm (s : Word k) := (pr_slot s (fun x => f x - g x ≠ b)).le.trans h
  have hr := pr_union_bound hm
  rw [size_word] at hr
  unfold error at hg ⊢
  refine combine hg hr ?_
  intro c he ht
  push Not at he ht ⊢
  have hd : diff uᶜ (f-g) (upper u c) = 0 := by
    rw [← diff_const uᶜ hu b (upper u c)]
    apply signed_congr
    intro t htu
    have hdis : Disjoint u t := Finset.disjoint_left.mpr fun j hju hjt =>
      (mem_compl.mp (htu hjt)) hju
    have hx : slot t (upper u c) = slot (u ∪ t) c := by
      simp only [upper,slot_eq,sum_union hdis,add_assoc]
    rw [hx]
    exact ht _
  rw [diff_sub,sub_eq_zero] at hd
  rw [← he,face,face,hd]

lemma common_one {a : Word k → Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (ha : Laws a m η) (hb : 0 ≤ B)
    (hm : ∀ u, u.card ≤ m → ∀ c j, |(a u c j : ℝ)| ≤ B)
    (hs : Small k η) {v : Word k} (hv : v.card = m)
    {f : H → J → ℝ} (hf : error a f v ≤ repairCost k * η)
    (hz : error a f ∅ ≤ descentCost k * η) (u : Word k) (hu : u.card ≤ m) :
    error a f u ≤ commonCost k * η := by
  by_cases he : u = v
  · subst u
    have h₁ : repairCost k ≤ commonCost k :=
      le_add_of_nonneg_right (mul_nonneg (volume_pos k).le
        (mul_nonneg (by norm_num) (descentCost_pos k).le))
    exact hf.trans (mul_le_mul_of_nonneg_right h₁ hη)
  have hn : uᶜ.Nonempty := by
    by_contra h
    have heq := eq_empty_of_forall_notMem (s := uᶜ) (fun i hi => h ⟨i,hi⟩)
    have huniv : u = univ := by simpa using congrArg Compl.compl heq
    exact he (eq_of_subset_of_card_le (huniv ▸ subset_univ v) (hv.symm ▸ hu)).symm
  obtain ⟨g,_,_,hg,hg'⟩ := individual hη ha hb hm hs.cochain u hu
  obtain ⟨b,hb'⟩ := match_bottom hη hs hz hg'
  exact (face_compare hb' u hn hg).trans_eq (by unfold commonCost; ring)

def Good (a : Word k → Params k H → J → ℤ) (m : ℕ) (f : H → J → ℝ) (c : Params k H) :=
  ∀ u, u.card ≤ m → face u f c = castRow (a u c)

lemma common_all {a : Word k → Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (ha : Laws a m η) (hb : 0 ≤ B)
    (hm : ∀ u, u.card ≤ m → ∀ c j, |(a u c j : ℝ)| ≤ B)
    (hs : Small k η) {v : Word k} (hv : v.card = m)
    {f : H → J → ℝ} (hf : error a f v ≤ repairCost k * η)
    (hz : error a f ∅ ≤ descentCost k * η) :
    pr (fun c => ¬Good a m f c) ≤ volume k * commonCost k * η := by
  let P := fun u c => u.card ≤ m ∧ face u f c ≠ castRow (a u c)
  have he (u : Word k) : pr (P u) ≤ commonCost k * η := by
    by_cases hu : u.card ≤ m
    · exact (pr_mono (fun _ h => h.2)).trans (common_one hη ha hb hm hs hv hf hz u hu)
    · simpa [P,hu,Gowers.pr_expect] using mul_nonneg (commonCost_pos k).le hη
  rw [mul_assoc,← size_word]
  refine (pr_mono ?_).trans (pr_union_bound he)
  intro c hc
  unfold Good at hc
  push Not at hc
  exact hc

#print axioms common_all
end Cyclic.Orders.Moments
end
