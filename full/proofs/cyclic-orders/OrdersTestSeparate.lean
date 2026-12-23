import OrdersTestNorm

/-! Inject the entire family of binary perturbations of good
padding labels. All earlier errors have a common upper bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable {δ : ℝ} {z : W → Z m} {a : Fin n → Z m}

omit [Fintype W] in
theorem witness (χ : Signal m) (hδ : 0 ≤ δ)
    (x y : W × (Fin n → Bool)) (i : Fin n)
    (he : encoded z a x = encoded z a y)
    (hi : x.2 i ≠ y.2 i) (hl : ∀ j, i < j → x.2 j = y.2 j)
    (hx : χ.length (z x.1) ≤ δ) (hy : χ.length (z y.1) ≤ δ)
    (hp : ∀ j, j < i → χ.length (a j) ≤ δ) :
    χ.length (a i) ≤ (2+n)*δ := by
  let d := fun j => bit (a j) (x.2 j)-bit (a j) (y.2 j)
  have hb (j : Fin n) (h : x.2 j ≠ y.2 j) : χ.length (d j) = χ.length (a j) := by
    unfold d bit
    cases ex : x.2 j <;> cases ey : y.2 j <;> simp [ex,ey,χ.neg] at h ⊢
  have hs : z y.1-z x.1 = ∑ j, d j := by
    unfold encoded at he
    unfold d
    rw [sum_sub_distrib]
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← he,add_comm _ (z x.1)]
  rw [← add_sum_erase _ _ (mem_univ i)] at hs
  have hh : χ.length (∑ j ∈ univ.erase i, d j) ≤ n*δ := by
    apply (χ.sum _ _).trans
    have h (j) (hj : j ∈ univ.erase i) : χ.length (d j) ≤ δ := by
      by_cases he : x.2 j = y.2 j
      · rw [show d j = 0 by simp [d,he],χ.zero];exact hδ
      rw [hb j he]
      exact hp j (lt_of_le_of_ne (le_of_not_gt (mt (hl j) he)) (mem_erase.mp hj).1)
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card (erase_subset _ _)).trans_eq (by rw [card_univ,Fintype.card_fin]))) hδ
  rw [← hb i hi,eq_sub_of_add_eq hs.symm]
  exact (χ.sub _ _).trans (((add_le_add ((χ.sub _ _).trans (add_le_add hy hx)) hh)).trans_eq
    (by ring))

#print axioms witness
end Cyclic.Orders.Joint.Test
end
