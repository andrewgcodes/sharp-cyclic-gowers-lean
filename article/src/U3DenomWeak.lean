import CubeHierarchy
import PFR.WeakPFR

/-! Integer weak PFR with a sumset hypothesis and binary parameters.
Ruzsa's inequality converts the sumset bound to a difference bound,
squaring the doubling factor. -/

noncomputable section
namespace Cyclic.U3.Denom
open Finset Cube
open scoped Pointwise Classical
set_option autoImplicit false

theorem weak (a n : ℕ) {ι : Type} [Fintype ι] (B : Finset (ι → ℤ))
    (hB : B.Nonempty) (hD : len (B+B) ≤ (2:ℝ)^(a*n) * len B) :
    ∃ T ⊆ B, T.Nonempty ∧ len B / (2:ℝ)^(34*a*n) ≤ len T ∧
      Module.finrank ℤ (vectorSpan ℤ (T : Set (ι → ℤ))) ≤ 80*a*n := by
  have hdiff : len (B-B) ≤ (2:ℝ)^(2*a*n)*len B := by
    have h₁ : len (B-B)*len B ≤ len (B+B)*len (B+B) := by
      unfold len
      exact_mod_cast ruzsa_triangle_inequality_sub_add_add B B B
    apply le_of_mul_le_mul_right _ (len_pos hB)
    apply (h₁.trans (mul_self_le_mul_self (len_nonneg _) hD)).trans_eq
    rw [show 2*a*n = a*n+a*n by ring,pow_add]
    ring
  have hset : (Nat.card ((B : Set (ι → ℤ)) - (B : Set (ι → ℤ))) : ℝ) ≤
      (2:ℝ)^(2*a*n)*Nat.card B := by
    rw [← coe_sub,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.card_eq_finsetCard]
    exact hdiff
  obtain ⟨S,hS,hsize,hfin⟩ := weak_PFR_int (G := ι → ℤ) (A := (B : Set (ι → ℤ)))
    (Finset.coe_nonempty.mpr hB) (K := (2:ℝ)^(2*a*n)) hset
  have hf := B.finite_toSet.subset hS
  let T := hf.toFinset
  have he : (T : Set (ι → ℤ)) = S := hf.coe_toFinset
  have ht : len B / (2:ℝ)^(34*a*n) ≤ len T := by
    rw [← he,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.card_coe_set_eq,
      Set.ncard_coe_finset,Real.rpow_neg (by positivity),show (17:ℝ) = ↑(17:ℕ) by norm_num,
      Real.rpow_natCast,← pow_mul,show 2*a*n*17 = 34*a*n by ring] at hsize
    rw [div_eq_inv_mul]
    exact hsize
  have hne : T.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((div_pos (len_pos hB) (by positivity)).trans_le ht))
  refine ⟨T,by rw [← coe_subset,he]; exact hS,hne,ht,?_⟩
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have heq : 40 / Real.log 2 * Real.log ((2:ℝ)^(2*a*n)) = (↑(80*a*n:ℕ):ℝ) := by
    rw [Real.log_pow]
    push_cast
    field_simp
    ring
  rw [heq] at hfin
  rw [he]
  exact Nat.cast_le.mp hfin

#print axioms weak
end Cyclic.U3.Denom
end
