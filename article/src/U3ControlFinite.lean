import GowersTransfer

/-! Complete-block comparison for third Gowers norms. The exact grid
factorization is dimension-independent. Here we count three increments. -/
noncomputable section
namespace Cyclic.U3.Period
open Gowers Finset
open scoped BigOperators ComplexConjugate Classical
set_option autoImplicit false

/-- Nonnegative base and increments below ceil(L/4) give distinct cubes. -/
def blockBox (L : ℕ) (p : (Fin 3 → Fin ((L+3)/4)) × Fin ((L+3)/4)) :
    Block 3 L := by
  let z := fun w : Finset (Fin 3) => p.2.val + ∑ i ∈ w, (p.1 i).val
  have h (w : Finset (Fin 3)) : z w < L := by
    have hn := p.2.isLt
    have hw : w.card ≤ 3 := by simpa using card_le_univ w
    have hs : (∑ i ∈ w, (p.1 i).val) ≤ 3 * (((L+3)/4)-1) := by
      apply le_trans (sum_le_card_nsmul w _ (((L+3)/4)-1) ?_)
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ hw
      · intro i _
        have ht := (p.1 i).isLt
        omega
    unfold z
    omega
  refine ⟨fun w => ⟨z w, h w⟩, ?_⟩
  intro w i hi
  simp only [z, sum_insert hi, sum_empty, sum_singleton]
  omega

theorem blockBox_injective (L : ℕ) : Function.Injective (blockBox L) := by
  intro p q he
  have ht (w : Finset (Fin 3)) :
      p.2.val + (∑ i ∈ w, (p.1 i).val) = q.2.val + (∑ i ∈ w, (q.1 i).val) :=
    congrArg (fun z : Block 3 L => (z.val w).val) he
  have h0 : p.2.val = q.2.val := by simpa using ht ∅
  refine Prod.ext ?_ (Fin.ext h0)
  funext i
  apply Fin.ext
  simpa [h0] using ht {i}

theorem cubeCount_lower (L : ℕ) : ((L : ℝ) / 4) ^ 4 ≤ (cubeCount 3 L : ℝ) := by
  have hb : ((L+3)/4)^4 ≤ cubeCount 3 L := by
    simpa [cubeCount, show (4:ℕ) = 3+1 by rfl, pow_succ _ 3] using
      Fintype.card_le_of_injective _ (blockBox_injective L)
  apply le_trans _ (Nat.cast_le.mpr hb)
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact_mod_cast (show L ≤ (L+3)/4*4 by omega)


variable {N p : ℕ} [NeZero N] [NeZero p]

theorem padding_ratio (hp : 8*N ≤ p) :
    ((1 : ℝ)/32)^4 ≤ ((N : ℝ)/p)^4 * cubeCount 3 (copies N p) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cubeCount_lower _) (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by norm_num)
  have hc : (p : ℝ) ≤ 8 * (N * (copies N p : ℝ)) := by exact_mod_cast copies_lower hp
  have hq : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  field_simp
  linarith

theorem padding_U3 (hp : 8*N ≤ p) {f : ZMod N → ℂ} (hf : HalfSupported f) :
    U 3 f / 8 ≤ U 3 (padding p f) := by
  have he : U 3 (padding p f)^8 =
      ((N : ℝ)/p)^4 * cubeCount 3 (copies N p) * U 3 f ^ 8 :=
    padding_power (d := 3) (by decide) (by have := copies_upper N p; omega) hf
  apply (pow_le_pow_iff_left₀ (div_nonneg (U_nonneg _ _) (by norm_num))
    (U_nonneg _ _) (show (8:ℕ) ≠ 0 by decide)).mp
  rw [he, div_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((show ((8:ℝ)^8)⁻¹ ≤ (1/32)^4 by norm_num).trans
    (padding_ratio hp)) (by positivity)

theorem localize_pad (hN : 16 ≤ N) (hp : 8*N ≤ p) {f : ZMod N → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ t : ZMod N, (∀ x, ‖padding p (localize f t) x‖ ≤ 1) ∧
      U 3 f / 2048 ≤ U 3 (padding p (localize f t)) := by
  obtain ⟨t,ht⟩ := localization 3 f cutoff (fun _ => circleCut_nonneg _)
  have hl : U 3 f / 256 ≤ U 3 (localize f t) := by
    apply le_trans _ ht
    rw [div_eq_inv_mul,← one_div]
    exact mul_le_mul_of_nonneg_right (cutoff_mean hN) (U_nonneg _ _)
  exact ⟨t,repeat_bound (localize_bound hf t),by linarith [padding_U3 hp (localize_support f t)]⟩

theorem small {δ : ℝ} {f : ZMod N → ℂ} (hu : δ ≤ U 3 f) (hN : N < 16) :
    ∃ a : ZMod N, δ/16 ≤ corr f (chi a) := by
  obtain ⟨a,ha⟩ := U_correlation (d := 3) (by decide) f
  have hn : (N:ℝ) ≤ 16 := by exact_mod_cast hN.le
  have he : δ/16 ≤ U 3 f / N :=
    (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 16)).trans
      (div_le_div_of_nonneg_left (U_nonneg 3 f) (Nat.cast_pos.mpr (NeZero.pos N)) hn)
  exact ⟨-a,by simpa only [corr,chi_neg_left,hat] using he.trans ha⟩

#print axioms cubeCount_lower
#print axioms padding_U3
#print axioms localize_pad
#print axioms small
end Cyclic.U3.Period
