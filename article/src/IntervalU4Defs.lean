import GowersTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Normalized interval Gowers norms. The values on [0,N) are indexed
by ZMod N via the least representatives throughout. -/
noncomputable section
namespace Cyclic.Interval
open Gowers Finset
open scoped BigOperators
set_option autoImplicit false
variable {N : ℕ} [NeZero N] {δ : ℝ}

def extend (f : ZMod N → ℂ) (x : ZMod (8*N)) :=
  if x.val < N then f (x.val : ZMod N) else 0

def U (j : ℕ) (f : ZMod N → ℂ) :=
  Gowers.U j (extend f) / Gowers.U j (extend (fun _ : ZMod N => 1))

omit [NeZero N] in
lemma extend_eq (f : ZMod N → ℂ) : extend f = repeatBlocks (8*N) 1 f := by
  ext x
  simp only [extend,repeatBlocks,mul_one]

omit [NeZero N] in
lemma extend_bound {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod (8*N)) :
    ‖extend f x‖ ≤ 1 := by
  rw [extend_eq]
  exact repeat_bound hf _

lemma avg_extend (f : ZMod N → ℂ) (g : ZMod (8*N) → ℂ) :
    (𝔼 x, extend f x * g x) = (𝔼 x : ZMod N, f x * g (x.val : ZMod (8*N))) / 8 := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [extend_eq,Fintype.expect_eq_sum_div_card,ZMod.card,block_sum (by omega),Fin.sum_univ_one]
  simp only [Fin.val_zero,atBlock,mul_zero,add_zero,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma extend_corr (f : ZMod N → ℂ) (g : ZMod (8*N) → ℂ) :
    corr (extend f) g ≤ ‖𝔼 x : ZMod N, f x * g (x.val : ZMod (8*N))‖ := by
  rw [corr,avg_extend,norm_div]
  exact div_le_self (norm_nonneg _) (by norm_num)

lemma denominator (j : ℕ) : 1/8 ≤ Gowers.U j (extend (fun _ : ZMod N => 1)) := by
  have h := avg_extend (N := N) (fun _ => 1) (fun _ => 1)
  simp only [mul_one,Fintype.expect_const] at h
  apply le_trans _ (U_mean_le _ _)
  rw [h,norm_div]
  norm_num

lemma lower {j : ℕ} {f : ZMod N → ℂ} (hδ : 0 < δ) (hu : δ ≤ U j f) :
    δ/8 ≤ Gowers.U j (extend f) := by
  have hd := denominator (N := N) j
  rw [U,le_div_iff₀ ((by norm_num : (0:ℝ) < 1/8).trans_le hd)] at hu
  exact le_trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd hδ.le) hu

lemma log_bound (hδ : 0 < δ) (hu : δ ≤ 1) :
    1 ≤ Real.logb 2 (2/δ) ∧ Real.logb 2 (2/(δ/8)) ≤ 4 * Real.logb 2 (2/δ) := by
  have h1 : 1 ≤ Real.logb 2 (2/δ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one,le_div_iff₀ hδ]
    linarith
  refine ⟨h1,?_⟩
  rw [show (2:ℝ)/(δ/8) = 2^3 * (2/δ) by ring,Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
  norm_num
  linarith

lemma loss_bound (hδ : 0 < δ) (hu : δ ≤ 1) (c : ℕ) :
    (δ/2)^(4*c) ≤ (δ/8/2)^c := by
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_pow]
  have h := pow_le_pow_of_le_one hδ.le hu (by decide : 1 ≤ 4)
  linarith

#print axioms avg_extend
#print axioms denominator
#print axioms lower
end Cyclic.Interval
