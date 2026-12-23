import CoordRankCount
import CoordRankDim

/-!
# Thinning a projected graph
The only external input has precisely the integer weak PFR signature,
specialized to a finite power of ℤ with the affine dimension unfolded.
-/
noncomputable section
namespace Cyclic.Coord.Rank
open Finset Cube Module
open scoped Pointwise
set_option autoImplicit false

def WeakPFR : Prop :=
  ∀ {d : ℕ} {A : Set (Fin d → ℤ)} [Finite A], A.Nonempty → ∀ {K : ℝ},
    (Nat.card (A-A) : ℝ) ≤ K * Nat.card A →
    ∃ B : Set (Fin d → ℤ), B ⊆ A ∧ (Nat.card B : ℝ) ≥ K^(-17:ℝ) * Nat.card A ∧
      (finrank ℤ (vectorSpan ℤ B) : ℝ) ≤ (40/Real.log 2) * Real.log K

lemma weak_finset (hpfr : WeakPFR) {d : ℕ} {Y : Finset (Fin d → ℤ)}
    (hy : Y.Nonempty) {R : ℝ} (hr : 0 < R) (h : len (Y-Y) ≤ R * len Y) :
    ∃ B : Finset (Fin d → ℤ), B.Nonempty ∧ B ⊆ Y ∧ len Y / R^17 ≤ len B ∧
      (finrank ℤ (vectorSpan ℤ (B : Set (Fin d → ℤ))) : ℝ) ≤ (40/Real.log 2) * Real.log R := by
  have hd : (Nat.card ((Y : Set (Fin d → ℤ)) - (Y : Set (Fin d → ℤ))) : ℝ) ≤ R * Nat.card Y := by
    rw [← coe_sub,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.card_eq_finsetCard]
    exact h
  obtain ⟨B,hB,hsize,hfin⟩ := hpfr (d := d) (A := (Y : Set (Fin d → ℤ))) (Finset.coe_nonempty.mpr hy) (K := R) hd
  have hfb := Y.finite_toSet.subset hB
  let S := hfb.toFinset
  have he : (S : Set (Fin d → ℤ)) = B := hfb.coe_toFinset
  have hs : len Y / R^17 ≤ len S := by
    rw [← he,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.card_coe_set_eq,Set.ncard_coe_finset,Real.rpow_neg hr.le] at hsize
    rw [div_eq_inv_mul]
    simpa only [len,show (17:ℝ) = (↑(17:ℕ) : ℝ) by norm_num,Real.rpow_natCast] using hsize
  have hne : S.Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos.mp ((div_pos (len_pos hy) (pow_pos hr 17)).trans_le hs)
  exact ⟨S,hne,by rw [← coe_subset,he]; exact hB,hs,by rw [he]; exact hfin⟩

lemma log_rank {K : ℝ} {a L b : ℕ} (hk : 2 ≤ K) (hbits : K ≤ 2^L)
    (h : (b:ℝ) ≤ (40/Real.log 2)*Real.log (K^(3*a))) :
    b ≤ 120*a*L := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by linarith
  have h' := Real.log_le_log hK hbits
  rw [Real.log_pow] at h h'
  have hle : (b:ℝ) ≤ (120:ℝ)*a*L := by
    calc
      _ ≤ _ := h
      _ ≤ (40/Real.log 2)*((↑(3*a:ℕ) : ℝ) * ((L:ℝ)*Real.log 2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by push_cast; field_simp; ring
  exact_mod_cast hle

theorem thin (hpfr : WeakPFR) (a : ℕ) {H : Type} [AddCommGroup H] [DecidableEq H]
    {L d : ℕ} {K : ℝ} (A : Finset (H × (Fin d → ℤ))) (hA : A.Nonempty)
    (hL : 1 ≤ L) (hK : 2 ≤ K) (hbits : K ≤ 2^L) (hd : len (A-A) ≤ K^a * len A) :
    ∃ S ⊆ A, len A / K^(120*a+1) ≤ len S ∧
      finrank ℚ (Submodule.span ℚ (Set.range (fun x : ↥S => Short.rat x.val.2))) ≤
        (120*a+1)*L := by
  have hk : 0 < K := by linarith
  have hr := pow_pos hk (3*a)
  have hy := project_doubling hA hd
  obtain ⟨B,hB,hb,hs,hdim⟩ := weak_finset hpfr (vertical_nonempty hA) hr hy
  obtain ⟨S,hS,hsize,t,ht⟩ := popular hA hb hr hy hs
  refine ⟨S,hS,?_,?_⟩
  · rw [← pow_mul] at hsize
    exact (div_le_div_of_nonneg_left (len_nonneg A) (by positivity)
      (pow_le_pow_right₀ (show 1 ≤ K by linarith) (show 3*a*18 ≤ 120*a+1 by omega))).trans hsize
  · have h := log_rank hK hbits hdim
    apply (span_rank (B := (B : Set (Fin d → ℤ))) (S := S) (Finset.coe_nonempty.mpr hB) t ht).trans
    rw [add_mul,one_mul]
    exact Nat.add_le_add h hL

#print axioms weak_finset
#print axioms thin
end Cyclic.Coord.Rank
