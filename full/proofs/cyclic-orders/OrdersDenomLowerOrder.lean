import OrdersDenomLowerShift

/-! A nonzero off-diagonal translation entry deletes a nonempty
set of variables. The deleted blocks account exactly for the weight
increase of the resulting coefficient. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

theorem support_le (α : Label m r) : (support α).card ≤ m :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

@[simp] theorem mem_support {α : Label m r} {i : Fin m} :
    i ∈ support α ↔ α i ≠ none := by simp [support]

@[simp] theorem support_bot (m r : ℕ) : support (botLabel m r) = ∅ := by
  ext i
  simp [botLabel]

def Subface (β α : Label m r) := ∀ i, i ∈ support β → α i = β i

theorem Subface.subset {β α : Label m r} (h : Subface β α) : support β ⊆ support α := by
  intro i hi
  rw [mem_support,h i hi]
  exact mem_support.mp hi

theorem Subface.strict {β α : Label m r} (h : Subface β α) (hne : α ≠ β) :
    support β ⊂ support α := by
  refine ⟨h.subset,fun he => hne ?_⟩
  funext i
  by_cases hb : i ∈ support β
  · exact h i hb
  have ha := mt (@he i) hb
  exact (show α i = none from by simpa using ha).trans
      (show β i = none from by simpa using hb).symm

theorem entry_off {β α : Label m r} (h : ¬ Subface β α) (b : Vec (m*r)) :
    entry b β α = 0 := by
  unfold Subface at h
  push Not at h
  obtain ⟨i,hb,he⟩ := h
  apply prod_eq_zero (mem_univ i)
  have hi := mem_support.mp hb
  cases hβ : β i with
  | none => exact (hi hβ).elim
  | some j => rw [factor,if_neg (by rwa [hβ] at he)]

theorem entry_prod {β α : Label m r} (h : Subface β α) (b : Vec (m*r)) :
    entry b β α = ∏ i ∈ support α \ support β, factor b i (β i) (α i) := by
  symm
  refine prod_subset (subset_univ _) ?_
  intro i _ hi
  by_cases hb : i ∈ support β
  · rw [h i hb,factor_same]
  have ha : i ∉ support α := fun ha => hi (mem_sdiff.mpr ⟨ha,hb⟩)
  rw [show β i = none from by simpa using hb, show α i = none from by simpa using ha]
  rfl

theorem factor_deleted {β α : Label m r} {i : Fin m}
    (hi : i ∈ support α \ support β) :
    ∃ j : Fin r, ∀ b : Vec (m*r), factor b i (β i) (α i) = b (idx i j) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  have hn := mem_support.mp ha
  rw [show β i = none from by simpa using hb]
  cases he : α i with
  | none => exact (hn he).elim
  | some j => exact ⟨j,fun _ => rfl⟩

theorem order_mono (m r : ℕ) : Monotone (fun i => priority (order m r i)) :=
  Tuple.monotone_sort (fun i =>
    priority ((Fintype.equivFinOfCardEq (slot_card m r)).symm i))

theorem key_mono {a b : Slot m r} (h : key a ≤ key b) : priority a ≤ priority b := by
  simpa only [key,Equiv.apply_symm_apply] using order_mono m r h

theorem weight_mono (m r : ℕ) : Monotone (weight m r) := by
  have he (s : Slot m r) : wt s = max 1 (priority s) := by
    cases s with
    | time i => rfl
    | coeff α => exact (max_eq_right (by
        have := support_le α
        simp only [priority]
        omega : 1 ≤ priority (Slot.coeff α))).symm
  intro i j hij
  rw [weight,weight,he,he]
  exact max_le_max le_rfl (order_mono m r hij)

theorem time_lt_coeff (j : Fin (m*r)) (α : Label m r) :
    key (.time j : Slot m r) < key (.coeff α) := by
  by_contra! hn
  have he := key_mono hn
  have := support_le α
  simp only [priority] at he
  omega

theorem ordered (g h : Elt m r)
    (ho : ∀ a b : Slot m r, get g a ≠ 0 → get h b ≠ 0 → key a ≤ key b) :
    pack (op g h) = pack g + pack h := by
  have he : shift g.c h.a = g.c := by
    by_cases ha : h.a = 0
    · rw [ha,shift_zero]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
    have hz : g.c = 0 := by
      funext α
      by_contra hn
      exact (time_lt_coeff j α).not_ge (ho (.coeff α) (.time j) hn hj)
    rw [hz,zero_shift]
  funext i; revert i
  refine keys ?_
  intro s
  rw [Pi.add_apply,pack_key,pack_key,pack_key]
  cases s <;> simp only [op,get,he,Pi.add_apply]

#print axioms entry_prod
#print axioms weight_mono
#print axioms ordered
end Cyclic.Orders.Nil.Lower
end
