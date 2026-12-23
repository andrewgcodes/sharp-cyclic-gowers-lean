import OrdersCapacityDelivery

/-! Retain a set of coordinates determining the row space,
using no more coordinates than its actual rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ}

def Determines (W : Submodule ℚ (Fin d → ℚ)) (S : Finset (Fin d)) :=
  ∀ x ∈ W, (∀ i ∈ S, x i = 0) → x = 0

theorem axes (W : Submodule ℚ (Fin d → ℚ)) :
    ∃ S : Finset (Fin d), S.card ≤ finrank ℚ W ∧ Determines W S := by
  let F := univ.filter (Determines W)
  have hf : F.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fun x _ h => funext fun i => h i (mem_univ _)⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image F Finset.card hf
  have hs := (mem_filter.mp hS).2
  have h (i : S) : ∃ x : W, (x.val i ≠ 0) ∧ ∀ j : S, j ≠ i → x.val j = 0 := by
    have he : ¬Determines W (S.erase i.val) := fun hg =>
      (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_univ _,hg⟩))
    unfold Determines at he
    push Not at he
    obtain ⟨x,hx,h₀,hn⟩ := he
    have hi : x i ≠ 0 := by
      intro he
      apply hn
      apply hs x hx
      intro j hj
      by_cases h : j = i.val
      · exact h.symm ▸ he
      exact h₀ j (mem_erase.mpr ⟨h,hj⟩)
    exact ⟨⟨x,hx⟩,hi,fun j hj => h₀ j (mem_erase.mpr
      ⟨fun h => hj (Subtype.ext h),j.property⟩)⟩
  choose x hx hz using h
  have hi : LinearIndependent ℚ x := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrArg (fun y : W => y.val i.val) ha
    change (∑ j, a j • x j : W).val i.val = 0 at he
    rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_eq_single i] at he
    · change a i * (x i).val i = 0 at he
      exact (mul_eq_zero.mp he).resolve_right (hx i)
    · intro j _ hj
      change a j * (x j).val i = 0
      rw [hz j i (Ne.symm hj),mul_zero]
    simp
  exact ⟨S,by simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank,hs⟩

#print axioms axes
end Cyclic.Orders.Joint.Capacity
end
