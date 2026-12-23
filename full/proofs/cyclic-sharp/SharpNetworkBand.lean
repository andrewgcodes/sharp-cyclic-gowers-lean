import SharpNetworkTrim

/-! Rather than partitioning weights into bins, average over an anchor drawn
with weight w. A second comparison of weights puts a whole quadruple into
one band about that anchor. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

namespace Quad
variable {ι : Type} [Fintype ι] {d n : ℕ} {lab : ι → Z d} {w : ι → ℝ} {t : ℝ}

variable {f : Four ι → ℝ}

def Close (t a b : ℝ) := t*a ≤ b ∧ t*b ≤ a

lemma Close.flip {a b : ℝ} (h : Close t a b) : Close t b a := h.symm

lemma Close.trans {a b c : ℝ} (h : Close t a b) (e : Close t b c) (ht : 0 ≤ t) :
    Close (t^2) a c := by
  unfold Close
  rw [sq,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h.1 ht).trans e.1,
    (mul_le_mul_of_nonneg_left e.2 ht).trans h.2⟩

lemma by_cancel {a b c u : ℝ} (ha : 0 ≤ a) (hp : 0 < u)
    (h₁ : u ≤ a*c) (h₂ : u ≤ b*c) (h₃ : t*(a*c) ≤ u) (h₄ : t*(b*c) ≤ u) :
    Close t a b := by
  have hc := pos_of_mul_pos_right (hp.trans_le h₁) ha
  rw [← mul_assoc] at h₃ h₄
  exact ⟨le_of_mul_le_mul_right (h₃.trans h₂) hc,le_of_mul_le_mul_right (h₄.trans h₁) hc⟩

lemma Data.close (h : Data lab w f) {x : Four ι} (hx : x ∈ core t w f) :
    Close t (w x.1) (w x.2.1) ∧ Close t (w x.1) (w x.2.2.1) ∧
    Close t (w x.1) (w x.2.2.2) := by
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hx
  have hp := edges_pos he
  have c₁ := h.cap₁ x
  have c₂ := h.cap₂ x
  have c₃ := h.cap₃ x
  have c₄ := h.cap₄ x
  simp only [product,first,second,third,fourth,mul_assoc] at c₁ c₂ c₃ c₄ h₁ h₂ h₃ h₄
  refine ⟨by_cancel (h.nn _) hp c₂ c₁ h₂ h₁,?_,?_⟩
  · rw [mul_left_comm (w x.2.1) (w x.2.2.1)] at c₁ h₁
    exact by_cancel (h.nn _) hp c₃ c₁ h₃ h₁
  · rw [mul_comm (w x.2.2.1) (w x.2.2.2),
      mul_left_comm (w x.2.1) (w x.2.2.2)] at c₁ h₁
    exact by_cancel (h.nn _) hp c₄ c₁ h₄ h₁

def band (t : ℝ) (w : ι → ℝ) (a : ι) :=
  univ.filter (fun i => Close t (w a) (w i))

def weight (w : ι → ℝ) (I : Finset ι) := ∑ i ∈ I, w i

lemma Data.w_nn (h : Data lab w f) (I : Finset ι) : 0 ≤ weight w I :=
  sum_nonneg fun _ _ => h.nn _

lemma Data.w_le (h : Data lab w f) (I : Finset ι) : weight w I ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => h.nn _)).trans h.total

/-- Estimate mass on any set of positive edges by the product in the
first three positions, respecting two arbitrary nested restrictions. -/
lemma Data.marginal (h : Data lab w f) (I : Finset ι) (J : ι → Finset ι)
    {S : Finset (Four ι)} (hs : S ⊆ edges f)
    (hi : ∀ x ∈ S, x.1 ∈ I) (hj : ∀ x ∈ S, x.2.1 ∈ J x.1) :
    ∑ x ∈ S, f x ≤ ∑ i ∈ I, w i * weight w (J i) := by
  let T := univ.filter (fun x : Three ι => x.1 ∈ I ∧ x.2.1 ∈ J x.1)
  have hc : S.image fourth ⊆ T := by
    apply image_subset_iff.mpr
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hi x hx,hj x hx⟩
  have he : ∑ x ∈ T, product w x = ∑ i ∈ I, w i * weight w (J i) * ∑ k, w k := by
    have ee (i : ι) : ∑ j, ∑ k, (if i ∈ I ∧ j ∈ J i then w i * w j * w k else 0)
        = if i ∈ I then w i * weight w (J i) * (∑ k, w k) else 0 := by
      by_cases hh : i ∈ I
      · simp only [hh,true_and,if_true,sum_ite_irrel,sum_const_zero,← mul_sum,weight]
        rw [← sum_filter]
        simp only [filter_mem_eq_inter,univ_inter,← sum_mul,← mul_sum]
      · simp [hh]
    unfold T
    rw [sum_filter,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,product,ee]
    exact (sum_filter _ _).symm.trans (by simp)
  calc
    _ ≤ ∑ x ∈ S, product w (fourth x) := sum_le_sum fun x _ => h.cap₄ x
    _ = ∑ y ∈ S.image fourth, product w y := (sum_image (h.inj₄.mono hs)).symm
    _ ≤ ∑ y ∈ T, product w y := sum_le_sum_of_subset_of_nonneg hc fun y _ _ => h.prod_nn y
    _ = _ := he
    _ ≤ _ := sum_le_sum fun i _ => mul_le_of_le_one_right
      (mul_nonneg (h.nn i) (h.w_nn _)) h.total


lemma Data.one_slot (h : Data lab w f) {I : Finset ι} {S : Finset (Four ι)}
    (hs : S ⊆ edges f) (hi : ∀ x ∈ S, x.1 ∈ I) : ∑ x ∈ S, f x ≤ weight w I :=
  (h.marginal I (fun _ => univ) hs hi (fun _ _ => mem_univ _)).trans
    (sum_le_sum fun i _ => mul_le_of_le_one_right (h.nn i) (h.w_le _))

lemma Data.thick (h : Data lab w f) (ht : 0 < t) (hh : 6*t ≤ ∑ x, f x) :
    ∃ S ⊆ core t w f, t ≤ ∑ x ∈ S, f x ∧
      ∀ x ∈ S, t ≤ weight w (band t w x.1) := by
  let P := fun x : Four ι => t ≤ weight w (band t w x.1)
  let I := univ.filter fun i => weight w (band t w i) < t
  let B := (core t w f).filter (fun x => ¬ P x)
  have hb : ∑ x ∈ B, f x ≤ t := by
    have h₁ : B ⊆ edges f := (filter_subset _ _).trans (filter_subset _ _)
    have h₂ (x) (hx : x ∈ B) : x.1 ∈ I :=
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hx).2⟩
    have h₃ (x) (hx : x ∈ B) : x.2.1 ∈ band t w x.1 :=
      mem_filter.mpr ⟨mem_univ _,(h.close (mem_filter.mp hx).1).1⟩
    calc
      _ ≤ ∑ i ∈ I, w i * weight w (band t w i) := h.marginal I (band t w) h₁ h₂ h₃
      _ ≤ ∑ i ∈ I, w i * t := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le (h.nn i)
      _ ≤ t := by rw [← sum_mul]; exact mul_le_of_le_one_left ht.le (h.w_le _)
  refine ⟨_,filter_subset P _,?_,fun x hx => (mem_filter.mp hx).2⟩
  have hs := sum_filter_add_sum_filter_not (core t w f) P f
  unfold B at hb
  linarith only [hs,hb,h.trim ht.le,hh]

/-- A weighted average selects the centre of a single band. This does
not require bounding the number of occupied scales. -/
lemma Data.anchor (h : Data lab w f) (ht : 0 < t) {S : Finset (Four ι)}
    (hs : t ≤ ∑ x ∈ S, f x) (hc : ∀ x ∈ S, t ≤ weight w (band t w x.1)) :
    ∃ i, t^2 ≤ ∑ x ∈ S with i ∈ band t w x.1, f x := by
  let M := fun i => ∑ x ∈ S with i ∈ band t w x.1, f x
  have hl : t^2 ≤ ∑ i, w i * M i := by
    calc
      _ ≤ t * ∑ x ∈ S, f x := by rw [sq]; exact mul_le_mul_of_nonneg_left hs ht.le
      _ ≤ ∑ x ∈ S, weight w (band t w x.1) * f x := by
        rw [mul_sum]
        exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hc x hx) (h.pos _)
      _ = _ := by
        simp only [M,weight,sum_filter,mul_sum,mul_ite,mul_zero]
        rw [sum_comm (s := (univ : Finset ι))]
        apply sum_congr rfl
        intro x _
        rw [← sum_filter,sum_mul,filter_mem_eq_inter,univ_inter]
  have hn : (univ : Finset ι).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hl
    exact (pow_pos ht _).not_ge hl
  obtain ⟨i,_,hi⟩ := exists_max_image univ M hn
  have hm : 0 ≤ M i := sum_nonneg (fun x _ => h.pos x)
  refine ⟨i,hl.trans ?_⟩
  calc
    _ ≤ ∑ j, w j * M i := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (h.nn j)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hm h.total

def Within (I : Finset ι) (x : Four ι) := x.1 ∈ I ∧ x.2.1 ∈ I ∧
  x.2.2.1 ∈ I ∧ x.2.2.2 ∈ I

theorem Data.select (h : Data lab w f) (ht : 0 < t) (ht' : t ≤ 1)
    (hh : 6*t ≤ ∑ x, f x) :
    ∃ i, ∃ S ⊆ edges f, t^2 ≤ ∑ x ∈ S, f x ∧
      ∀ x ∈ S, Within (band (t^2) w i) x := by
  obtain ⟨S,hs,hl,hth⟩ := h.thick ht hh
  obtain ⟨i,hi⟩ := h.anchor ht hl hth
  refine ⟨i,_,(filter_subset _ _).trans (hs.trans (filter_subset _ _)),hi,?_⟩
  intro x hx
  obtain ⟨he,hx'⟩ := mem_filter.mp hx
  have h₀ := Close.flip (mem_filter.mp hx').2
  have hself : Close t (w x.1) (w x.1) :=
    ⟨mul_le_of_le_one_left (h.nn _) ht',mul_le_of_le_one_left (h.nn _) ht'⟩
  obtain ⟨h₁,h₂,h₃⟩ := h.close (hs he)
  exact ⟨mem_filter.mpr ⟨mem_univ _,h₀.trans hself ht.le⟩,
    mem_filter.mpr ⟨mem_univ _,h₀.trans h₁ ht.le⟩,
    mem_filter.mpr ⟨mem_univ _,h₀.trans h₂ ht.le⟩,
    mem_filter.mpr ⟨mem_univ _,h₀.trans h₃ ht.le⟩⟩

#print axioms Data.select

end Quad
end Cyclic.Sharp
end
