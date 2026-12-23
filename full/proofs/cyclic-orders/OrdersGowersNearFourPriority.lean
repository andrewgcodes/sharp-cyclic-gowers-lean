import OrdersGowersNearFourPredictDefs

/-! Deterministic priority thinning. Keep all points with one chosen
label, remove all points assigning that label substantial mass, then
repeat. At each step the retained fraction pays for the removals. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Priority
open Finset
open Cube (len)
open scoped Classical
set_option autoImplicit false
variable {X V : Type} [DecidableEq V] {α : ℝ} (f : X → V) (ν : X → V → ℝ)

private lemma choose_label (D : Finset X) (hd : D.Nonempty)
    (hn : ∀ x v, 0 ≤ ν x v) (hs : ∀ x, ∑ v ∈ D.image f, ν x v ≤ 1) :
    ∃ v ∈ D.image f, α * len (D.filter (fun x => α ≤ ν x v)) ≤
      len (D.filter (fun x => f x = v)) := by
  have count (v) : α * len (D.filter (fun x => α ≤ ν x v)) ≤ ∑ x ∈ D, ν x v := by
    rw [len,mul_comm,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hn _ _))
  have total : ∑ v ∈ D.image f, len (D.filter (fun x => f x = v)) = len D := by
    have ht (v) : len (D.filter (fun x => f x = v)) =
        ∑ x ∈ D, if f x = v then (1:ℝ) else 0 := by simp [len]
    simp_rw [ht]
    rw [sum_comm]
    refine (sum_congr (s₂ := D) (g := fun _ => (1:ℝ)) rfl ?_).trans (by simp [len])
    intro x hx
    rw [sum_ite_eq,if_pos (mem_image_of_mem f hx)]
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (hd.image f) (fun v hv => (h v hv).trans_le (count v))
  rw [total,sum_comm] at hh
  exact hh.not_ge ((sum_le_sum (fun x _ => hs x)).trans_eq (by simp [len]))

theorem thin [DecidableEq X] (D : Finset X) (hn : ∀ x v, 0 ≤ ν x v)
    (hs : ∀ x, ∑ v ∈ D.image f, ν x v ≤ 1)
    (hd : ∀ x ∈ D, α ≤ ν x (f x)) :
    ∃ S ⊆ D, α * len D ≤ len S ∧
      ∀ x ∈ S, ∀ y ∈ S, α ≤ ν x (f y) → α ≤ ν y (f x) → f x = f y := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hD
    · exact ⟨∅,Subset.refl _,by simp [len],by simp⟩
    obtain ⟨v,hv,hcost⟩ := choose_label (α := α) f ν D hD hn hs
    let K := D.filter (fun x => f x = v)
    let M := D.filter (fun x => α ≤ ν x v)
    have hKM : K ⊆ M := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hx' ▸ hd x hx⟩
    have hM : M ⊆ D := filter_subset ..
    have hproper : D \ M ⊂ D := by
      obtain ⟨x,hx,he⟩ := mem_image.mp hv
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 (hKM (mem_filter.mpr ⟨hx,he⟩))⟩
    have hs' (x) : ∑ v ∈ (D \ M).image f, ν x v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (image_mono f hproper.1) (fun _ _ _ => hn _ _)).trans (hs x)
    obtain ⟨S,hS,hsize,hstable⟩ := ih _ hproper hs' (fun x hx => hd x (hproper.1 hx))
    have hex (x) (hx : x ∈ S) : ¬α ≤ ν x v :=
      fun h => (mem_sdiff.mp (hS hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hS hx)).1,h⟩)
    refine ⟨K ∪ S,union_subset (filter_subset ..) (hS.trans hproper.1),?_,?_⟩
    · have hdis : Disjoint K S :=
        disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hS hx')).2 (hKM hx)
      have ht : len (D \ M) + len M = len D := by
        rw [len,len,len,← Nat.cast_add,card_sdiff_add_card_eq_card hM]
      rw [← ht,mul_add,add_comm]
      unfold len
      rw [card_union_of_disjoint hdis,Nat.cast_add]
      exact add_le_add hcost hsize
    intro x hx y hy hx' hy'
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · exact (hex y hy ((mem_filter.mp hx).2 ▸ hy')).elim
    · exact (hex x hx ((mem_filter.mp hy).2 ▸ hx')).elim
    exact hstable x hx y hy hx' hy'

#print axioms thin
end Cyclic.Orders.NearFour.Priority
end
