import OrdersDenomLower

/-! Translation along one coordinate changes precisely the coefficients
whose monomials omit that block. The difference reads one specified
coefficient from the next higher degree. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

variable (i : Fin m) (j : Fin r) (t : ℝ)

theorem idx_eq {u : Fin m} {v : Fin r} : idx i j = idx u v ↔ i = u ∧ j = v := by
  simp [idx]

theorem support_update (β : Label m r) :
    support (Function.update β i (some j)) = insert i (support β) := by
  ext u
  by_cases h : u = i <;> simp [h]

theorem support_update_card {β : Label m r} (h : β i = none) :
    (support (Function.update β i (some j))).card = (support β).card + 1 := by
  rw [support_update,card_insert_of_notMem (by simp [h])]

lemma factor_axis_eq {β α : Label m r} {u : Fin m}
    (h : factor (axis (idx i j) t) u (β u) (α u) ≠ 0) (he : α u ≠ β u) :
    u = i ∧ β u = none ∧ α u = some j := by
  cases hb : β u with
  | some v =>
    have hn : α u ≠ some v := by rwa [hb] at he
    exact (h (by rw [hb,factor,if_neg hn])).elim
  | none =>
    cases ha : α u with
    | none => exact (he (ha.trans hb.symm)).elim
    | some v =>
      rw [hb,ha,factor] at h
      obtain ⟨hu,hv⟩ := (idx_eq u v).mp (axis_support h)
      exact ⟨hu,rfl,congrArg some hv⟩

theorem entry_axis_support {β α : Label m r}
    (h : entry (axis (idx i j) t) β α ≠ 0) (hα : α ≠ β) :
    β i = none ∧ α = Function.update β i (some j) := by
  have hp (u : Fin m) : factor (axis (idx i j) t) u (β u) (α u) ≠ 0 :=
    fun hz => h (prod_eq_zero (mem_univ u) hz)
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hα
  obtain ⟨rfl,hb,ha⟩ := factor_axis_eq i j t (hp u) hu
  refine ⟨hb,?_⟩
  funext v
  by_cases he : v = u
  · rw [he,Function.update_self,ha]
  rw [Function.update_of_ne he]
  exact by_contra fun hne => he (factor_axis_eq u j t (hp v) hne).1

theorem entry_axis_update {β : Label m r} (hb : β i = none) :
    entry (axis (idx i j) t) β (Function.update β i (some j)) = t := by
  rw [entry,prod_eq_single i]
  · rw [hb,Function.update_self,factor,axis_self]
  · intro u _ hu
    rw [Function.update_of_ne hu,factor_same]
  · simp

theorem shift_axis_coeff (P : Coeff m r) (i : Fin m) (j : Fin r) (t : ℝ)
    (β : Label m r) :
    (shift P (axis (idx i j) t) - P) β =
      if β i = none then P (Function.update β i (some j)) * t else 0 := by
  rw [Pi.sub_apply,shift,← sum_erase_add _ _ (mem_univ β),entry_same,mul_one,
    add_sub_cancel_right]
  split
  next hb =>
    rw [sum_eq_single (Function.update β i (some j))]
    · rw [entry_axis_update i j t hb]
    · intro α hα he
      exact mul_eq_zero_of_right _ (by_contra fun hn =>
        he (entry_axis_support i j t hn (mem_erase.mp hα).1).2)
    intro hn
    exfalso
    apply hn
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro he
    have h := congrFun he i
    rw [Function.update_self,hb] at h
    contradiction
  next hb =>
    apply sum_eq_zero
    intro α hα
    exact mul_eq_zero_of_right _ (by_contra fun hn =>
      hb (entry_axis_support i j t hn (mem_erase.mp hα).1).1)

#print axioms shift_axis_coeff
end Cyclic.Orders.Nil.Lower
end
