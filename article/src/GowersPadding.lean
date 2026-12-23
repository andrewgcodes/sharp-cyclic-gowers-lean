import GowersDigits

/-!
Exact finite padding comparison. The window contains a whole number of blocks
and the comparison holds at every sufficiently large modulus, prime or not.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open scoped Classical
variable {N p L : ℕ} [NeZero N] [NeZero p]

def HalfSupported (f : ZMod N → ℂ) : Prop := ∀ x, f x ≠ 0 → Half x

omit [NeZero N] [NeZero p] in
theorem repeat_support {f : ZMod N → ℂ} (hf : HalfSupported f) (x : ZMod p)
    (hx : repeatBlocks p L f x ≠ 0) : Window N L x := by
  unfold repeatBlocks at hx
  split at hx
  · exact ⟨by assumption, hf _ hx⟩
  · contradiction

omit [NeZero N] [NeZero p] in
theorem repeat_bound {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod p) :
    ‖repeatBlocks p L f x‖ ≤ 1 := by
  unfold repeatBlocks
  split
  · exact hf _
  · simp

theorem sum_repeat (d : ℕ) (hp : 2 * (N*L) ≤ p) (f : ZMod N → ℂ) :
    (∑ z : Grid d (Window (p := p) N L), weight (repeatBlocks p L f) z.val) =
    (cubeCount d L : ℂ) * ∑ a : Grid d (Half (N := N)), weight f a.val := by
  let g := fun z : Grid d (Half (N := N)) × Block d L => weight f z.1.val
  have he (z : Grid d (Window (p := p) N L)) :
      weight (repeatBlocks p L f) z.val = g (digitEquiv d hp z) := by
    change weight _ _ = weight f (low z)
    refine prod_congr rfl fun w _ => ?_
    rw [repeatBlocks, if_pos (z.property.2 w).1]
    rfl
  rw [Fintype.sum_equiv (digitEquiv d hp) _ g he, Fintype.sum_prod_type]
  simp only [g, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, cubeCount]

theorem padding_power {f : ZMod N → ℂ} (hd : 0 < d) (hp : 2 * (N*L) ≤ p)
    (hf : HalfSupported f) :
    U d (repeatBlocks p L f) ^ (2^d) =
    ((N : ℝ)/p)^(d+1) * cubeCount d L * U d f ^ (2^d) := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_mul, Complex.ofReal_mul, U_pow hd, U_pow hd, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast,
      mixed_grid d _ _ (repeat_support hf), mixed_grid d Half f hf,
      sum_repeat d hp, ZMod.card, ZMod.card, div_pow]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hq : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

def copies (N p : ℕ) := p / (4*N)

def padding (p : ℕ) (f : ZMod N → ℂ) := repeatBlocks p (copies N p) f

omit [NeZero N] [NeZero p] in
theorem copies_upper (N p : ℕ) : 4 * (N * copies N p) ≤ p := by
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

omit [NeZero p] in
theorem copies_lower (hp : 8*N ≤ p) : p ≤ 8 * (N * copies N p) := by
  have h := Nat.mod_add_div p (4*N)
  have hl := Nat.mod_lt p (show 0 < 4*N by have := NeZero.pos N; omega)
  rw [mul_assoc] at h
  unfold copies
  omega

theorem padding_U4_pow (p : ℕ) [NeZero p] {f : ZMod N → ℂ} (hf : HalfSupported f) :
    U 4 (padding p f) ^ 16 =
    ((N : ℝ)/p)^5 * cubeCount 4 (copies N p) * U 4 f ^ 16 :=
  padding_power (d := 4) (by decide) (by have := copies_upper N p; omega) hf

theorem padding_ratio (hp : 8*N ≤ p) :
    ((1 : ℝ)/40)^5 ≤ ((N : ℝ)/p)^5 * cubeCount 4 (copies N p) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (cubeCount_lower _) (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by norm_num)
  have hc : (p : ℝ) ≤ 8 * (N * (copies N p : ℝ)) := by exact_mod_cast copies_lower hp
  have hq : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  field_simp
  linarith

theorem padding_U4 (hp : 8*N ≤ p) {f : ZMod N → ℂ} (hf : HalfSupported f) :
    U 4 f / 4 ≤ U 4 (padding p f) := by
  apply (pow_le_pow_iff_left₀ (div_nonneg (U_nonneg _ _) (by norm_num))
    (U_nonneg _ _) (show (16:ℕ) ≠ 0 by decide)).mp
  rw [padding_U4_pow _ hf, div_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((show ((4:ℝ)^16)⁻¹ ≤ (1/40)^5 by norm_num).trans
    (padding_ratio hp)) (by positivity)

#print axioms padding_power
#print axioms padding_U4_pow
#print axioms padding_U4
end Cyclic.Gowers
