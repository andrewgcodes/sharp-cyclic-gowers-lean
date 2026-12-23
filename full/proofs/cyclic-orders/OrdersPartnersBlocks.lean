import GowersTransfer

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Gowers
open scoped Classical BigOperators
set_option autoImplicit false

variable {N p L s : ℕ} [NeZero N] [NeZero p]

namespace Blocks

/-- Use the exact digit factorization on the trivial group. The
repeated constant function is the indicator of a one-eighth block,
so the norm of its mean gives the same loss in every order. -/
lemma block_mean (L : ℕ) [NeZero L] :
    ‖𝔼 x, repeatBlocks (8*L) L (fun _ : ZMod 1 => (1:ℂ)) x‖ = 1/8 := by
  let f := fun _ : ZMod 1 => (1:ℂ)
  have he := block_sum (L := L) (p := 8*L) (by omega : 1*L ≤ 8*L) f (fun _ => 1)
  simp only [mul_one,atBlock,f,Fintype.expect_const,Nat.cast_one,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [Fintype.expect_eq_sum_div_card,he,ZMod.card,norm_div,Complex.norm_natCast,
    Complex.norm_natCast,Nat.cast_mul,Nat.cast_ofNat]
  have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  field_simp

lemma block_ratio (hs : 0 < s) (L : ℕ) [NeZero L] :
    (1/8:ℝ)^(2^s) ≤ ((1:ℝ)/↑(8*L:ℕ))^(s+1) * (cubeCount s L:ℝ) := by
  let f := fun _ : ZMod 1 => (1:ℂ)
  have hhalf : HalfSupported f := by
    intro x _
    have hx := x.val_lt
    unfold Half
    omega
  have h := U_mean_le s (repeatBlocks (8*L) L f)
  rw [show ‖𝔼 x, repeatBlocks (8*L) L f x‖ = (1:ℝ)/8 from block_mean L] at h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) h (2^s)
  rw [padding_power hs (by omega : 2*(1*L) ≤ 8*L) hhalf] at hh
  simpa only [f,U_const,norm_one,one_pow,mul_one,Nat.cast_one] using hh

lemma padding_gain (hs : 0 < s) (hp : 8*N ≤ p) :
    (1/8:ℝ)^(2^s) ≤ ((N:ℝ)/p)^(s+1) * cubeCount s (copies N p) := by
  have hN := NeZero.pos N
  have hl : 0 < copies N p := Nat.div_pos (by omega) (by omega)
  let _ : NeZero (copies N p) := ⟨hl.ne'⟩
  apply (block_ratio hs (copies N p)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (NeZero.pos p)),one_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  have h : (p:ℝ) ≤ 8 * ((N:ℝ) * copies N p) := by exact_mod_cast copies_lower hp
  linarith

theorem padding_norm (hs : 0 < s) (hp : 8*N ≤ p) {f : ZMod N → ℂ}
    (hf : HalfSupported f) :
    U s f / 8 ≤ U s (padding p f) := by
  apply (pow_le_pow_iff_left₀ (div_nonneg (U_nonneg _ _) (by norm_num))
    (U_nonneg _ _) (show (2:ℕ)^s ≠ 0 by positivity)).mp
  unfold padding
  rw [padding_power hs (by have := copies_upper N p; omega) hf,
    div_eq_inv_mul,← one_div,mul_pow]
  exact mul_le_mul_of_nonneg_right (padding_gain hs hp) (pow_nonneg (U_nonneg _ _) _)

theorem localize_pad (hs : 0 < s) (hN : 16 ≤ N) (hp : 8*N ≤ p) {f : ZMod N → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ t : ZMod N, (∀ x, ‖padding p (localize f t) x‖ ≤ 1) ∧
      U s f / 2048 ≤ U s (padding p (localize f t)) := by
  obtain ⟨t,ht⟩ := localization s f cutoff (fun _ => circleCut_nonneg _)
  have hu : 1/256 * U s f ≤ U s (localize f t) :=
    (mul_le_mul_of_nonneg_right (cutoff_mean hN) (U_nonneg _ _)).trans ht
  refine ⟨t,repeat_bound (localize_bound hf t),?_⟩
  linarith [padding_norm hs hp (localize_support f t)]

#print axioms padding_norm
#print axioms localize_pad
end Blocks

end Cyclic.Orders.Nil
end
