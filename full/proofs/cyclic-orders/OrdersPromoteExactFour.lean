import OrdersPromoteExactFourLarge
import OrdersPromoteExactFourMultiplicity

/-! Scale-uniform arithmetic halving. The test set can lose t¹⁷
bits, but the labels only pay t⁸ bits. The error set can be infinite. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical Pointwise
set_option autoImplicit false

namespace Halve
variable {A C t s B : ℕ}

lemma change_cost (hs : s ≤ B*t) (hb : 1 ≤ B) {i : ℕ} (hi : i ≤ 17) :
    (C+1)*s^i ≤ (C+1)*B^17*t^i := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hs i).trans ((mul_pow _ _ _).le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hi)))

theorem uniform (h : Large) : Halving := by
  intro A hA
  obtain ⟨C,hC,hlarge⟩ := h A hA
  let T := max A (2^20)
  let B := T + 2^(A*T^17)
  have hB : 1 ≤ B := hA.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨(C+1)*B^17,Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hB),?_⟩
  intro t ht L G I _ _ S P hS hP hd M V hv hcov
  obtain ⟨s,hs,hst,hsb,hcase⟩ :
      ∃ s, T ≤ s ∧ t ≤ s ∧ s ≤ B*t ∧ (t=s ∨ 2^(A*t^17) ≤ s) := by
    by_cases hT : T ≤ t
    · exact ⟨t,hT,le_rfl,Nat.le_mul_of_pos_left _ hB,.inl rfl⟩
    have hb : T ≤ B := Nat.le_add_right _ _
    exact ⟨B,hb,by omega,Nat.le_mul_of_pos_right _ (by omega),.inr
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (le_of_not_ge hT) 17))).trans (Nat.le_add_left _ _))⟩
  have hd' : (S-S).card ≤ 2^(A*s^8)*S.card :=
    hd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hst _))))
  obtain ⟨hu,hh⟩ := max_le_iff.mp hs
  obtain ⟨S',hS',P',hP',Z,hz,h₁,h₂,hz',h₃⟩ := hlarge s hh hu S P hS hP hd' M
    (sums (2^(s^9)) V) (hv.iter _)
    (fun i hi => lift_input (deltas_symm _ hP) hv hA (hcov i hi) (by omega) hcase)
  have he : C*s^8 ≤ (C+1)*B^17*t^8 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans (change_cost hsb hB (by decide))
  have hf : C*s^17 ≤ (C+1)*B^17*t^17 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans (change_cost hsb hB le_rfl)
  have hg : C*s^9+s^9 ≤ (C+1)*B^17*t^9 := by
    rw [← Nat.succ_mul]
    exact change_cost hsb hB (by decide)
  refine ⟨S',hS',P',hP',Z,hz,?_,?_,hz',?_⟩
  · exact h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
  · exact h₂.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hf))
  rw [← sums_mul,← pow_add] at h₃
  exact h₃.mono (sums_order hz.1 (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hst _)))
    (sums_order hv.1 (Nat.pow_le_pow_right (by decide) hg)) hf

end Halve

theorem halving : Halving := Halve.uniform Halve.large

#print Halving
#print axioms halving
end Cyclic.Orders.NearFour.Exact
end
