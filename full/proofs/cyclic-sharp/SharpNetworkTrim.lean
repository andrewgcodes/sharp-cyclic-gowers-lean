import SharpNetworkDefs

/-! Removing triples for which the dominating product greatly exceeds
the quadruple weight loses at most the cutoff per omitted slot. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

namespace Quad
variable {ι : Type} [Fintype ι] {d n : ℕ} {lab : ι → Z d} {w : ι → ℝ} {t : ℝ}

abbrev Four (ι : Type) := ι × ι × ι × ι
abbrev Three (ι : Type) := ι × ι × ι

def first (x : Four ι) := x.2
def second (x : Four ι) : Three ι := (x.1,x.2.2)
def third (x : Four ι) : Three ι := (x.1,x.2.1,x.2.2.2)
def fourth (x : Four ι) : Three ι := (x.1,x.2.1,x.2.2.1)

def product (w : ι → ℝ) (u : Three ι) := w u.1 * w u.2.1 * w u.2.2
def equation (lab : ι → Z d) (x : Four ι) :=
  lab x.1 - lab x.2.1 - lab x.2.2.1 + lab x.2.2.2 = 0

structure Data (lab : ι → Z d) (w : ι → ℝ) (f : Four ι → ℝ) : Prop where
  inj : Function.Injective lab
  nn : ∀ i, 0 ≤ w i
  total : (∑ i, w i) ≤ 1
  pos : ∀ x, 0 ≤ f x
  edge : ∀ x, 0 < f x → equation lab x
  cap₁ : ∀ x, f x ≤ product w (first x)
  cap₂ : ∀ x, f x ≤ product w (second x)
  cap₃ : ∀ x, f x ≤ product w (third x)
  cap₄ : ∀ x, f x ≤ product w (fourth x)

variable {f : Four ι → ℝ} {S : Finset (Four ι)}

def edges (f : Four ι → ℝ) := univ.filter (fun x => 0 < f x)

lemma edges_pos {x : Four ι} (hx : x ∈ edges f) : 0 < f x := (mem_filter.mp hx).2

lemma Data.is_edge (h : Data lab w f) {x} (hx : x ∈ edges f) :
    equation lab x := h.edge _ (edges_pos hx)

lemma Data.inj₁ (h : Data lab w f) : Set.InjOn first (↑(edges f) : Set (Four ι)) := by
  rintro ⟨i,j,k,l⟩ hx ⟨i',j',k',l'⟩ hy he
  change (j,k,l) = (j',k',l') at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have eq := (h.is_edge hx).trans (h.is_edge hy).symm
  exact Prod.ext (h.inj (sub_left_injective (sub_left_injective (add_right_cancel eq)))) rfl

lemma Data.inj₂ (h : Data lab w f) : Set.InjOn second (↑(edges f) : Set (Four ι)) := by
  rintro ⟨i,j,k,l⟩ hx ⟨i',j',k',l'⟩ hy he
  change (i,k,l) = (i',k',l') at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have eq := (h.is_edge hx).trans (h.is_edge hy).symm
  have e : j = j' := h.inj (sub_right_injective (sub_left_injective (add_right_cancel eq)))
  rw [e]

lemma Data.inj₃ (h : Data lab w f) : Set.InjOn third (↑(edges f) : Set (Four ι)) := by
  rintro ⟨i,j,k,l⟩ hx ⟨i',j',k',l'⟩ hy he
  change (i,j,l) = (i',j',l') at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have eq := (h.is_edge hx).trans (h.is_edge hy).symm
  have e : k = k' := h.inj (sub_right_injective (add_right_cancel eq))
  rw [e]

lemma Data.inj₄ (h : Data lab w f) : Set.InjOn fourth (↑(edges f) : Set (Four ι)) := by
  rintro ⟨i,j,k,l⟩ hx ⟨i',j',k',l'⟩ hy he
  change (i,j,k) = (i',j',k') at he
  obtain ⟨rfl,e⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have eq := (h.is_edge hx).trans (h.is_edge hy).symm
  have e : l = l' := h.inj (add_left_cancel eq)
  rw [e]

lemma Data.prod_nn (h : Data lab w f) (x : Three ι) : 0 ≤ product w x :=
  mul_nonneg (mul_nonneg (h.nn _) (h.nn _)) (h.nn _)

lemma Data.prod_sum (h : Data lab w f) : ∑ y, product w y ≤ 1 := by
  simp only [Three,Fintype.sum_prod_type,product,← mul_sum,← sum_mul]
  exact mul_le_one₀ (mul_le_one₀ h.total (sum_nonneg fun _ _ => h.nn _) h.total)
    (sum_nonneg fun _ _ => h.nn _) h.total

lemma Data.sum_le (h : Data lab w f) {π : Four ι → Three ι}
    (hi : Set.InjOn π (↑(edges f) : Set (Four ι))) :
    ∑ x ∈ edges f, product w (π x) ≤ 1 := by
  rw [← sum_image hi]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => h.prod_nn _)).trans h.prod_sum

def Good (t : ℝ) (w : ι → ℝ) (f : Four ι → ℝ) (x : Four ι) :=
  t * product w (first x) ≤ f x ∧ t * product w (second x) ≤ f x ∧
  t * product w (third x) ≤ f x ∧ t * product w (fourth x) ≤ f x

def core (t : ℝ) (w : ι → ℝ) (f : Four ι → ℝ) := (edges f).filter (Good t w f)

lemma Data.trim (h : Data lab w f) (ht : 0 ≤ t) :
    ∑ x, f x ≤ (∑ x ∈ core t w f, f x) + 4*t := by
  have he : ∑ x ∈ edges f, f x = ∑ x, f x :=
    sum_subset (subset_univ _) fun x hx e =>
      le_antisymm (le_of_not_gt (fun hh => e (mem_filter.mpr ⟨hx,hh⟩))) (h.pos _)
  rw [← he,core,sum_filter]
  let extra := fun x => product w (first x) + product w (second x) +
    product w (third x) + product w (fourth x)
  have hs : (∑ x ∈ edges f, extra x) ≤ 4 := by
    simp only [extra,sum_add_distrib]
    linarith only [h.sum_le h.inj₁,h.sum_le h.inj₂,h.sum_le h.inj₃,h.sum_le h.inj₄]
  apply le_trans _ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs ht).trans_eq (mul_comm _ _)))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hn (y : Three ι) := mul_nonneg ht (h.prod_nn y)
  dsimp only [extra]
  split
  · rw [mul_add,mul_add,mul_add]
    linarith only [hn (first x),hn (second x),hn (third x),hn (fourth x)]
  next he =>
    unfold Good at he
    simp only [not_and_or,not_le] at he
    rcases he with h' | h' | h' | h' <;>
      linarith only [h',hn (first x),hn (second x),hn (third x),hn (fourth x)]

#print axioms Data.trim

end Quad
end Cyclic.Sharp
end
