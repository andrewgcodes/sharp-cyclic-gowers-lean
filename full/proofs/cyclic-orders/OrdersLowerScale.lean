import OrdersDenomLowerDefs
import SharpControlSegmentDimension

/-! Interpolation of the full multiaffine family. For thresholds too
large for one axis in each block the single-block family suffices, by
monotonicity in the Gowers order. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Sharp.Obstruction (segment_scale segment_log)
set_option autoImplicit false

def scale (m : ℕ) : ℝ := ((2*(m:ℝ) + 3)⁻¹)^m

lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

theorem choose_blocks {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ b r : ℕ, 1 ≤ b ∧ b ≤ m ∧ 1 ≤ r ∧ δ ≤ (1/4:ℝ)^(b*r) ∧
      scale m * Real.logb 2 (2/δ)^m ≤ (dim b r:ℝ) := by
  obtain ⟨q,hq,hlo,hhi⟩ := segment_scale hδ hu
  obtain ⟨hl,hb⟩ := segment_log hlo.le (by linarith)
  have estimate (t : ℕ) (ht : q < m*t) :
      scale m * Real.logb 2 (2/δ)^m ≤ (t:ℝ)^m := by
    rw [scale,← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [inv_mul_le_iff₀ (by positivity : 0 < 2*(m:ℝ)+3)]
    have h₁ : (q:ℝ) ≤ m*t := by exact_mod_cast ht.le
    have ht' : 1 ≤ t := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ht; omega)
    have h₂ : (1:ℝ) ≤ t := by exact_mod_cast ht'
    linarith
  by_cases hmq : m ≤ q
  · let r := q / m
    have hr : 1 ≤ r := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hmq)
    have ha : m*r ≤ q := Nat.mul_div_le _ _
    have he : q < m*(r+1) := (Nat.div_lt_iff_lt_mul hm).mp (by exact Nat.lt_succ_self r)
      |>.trans_eq (Nat.mul_comm _ _)
    refine ⟨m,r,hm,le_rfl,hr,hhi.trans (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) ha),(estimate _ he).trans ?_⟩
    rw [dim,Nat.cast_add (m*r),Nat.cast_pow]
    exact le_add_of_nonneg_left (by positivity)
  · refine ⟨1,1,le_rfl,hm,le_rfl,by simpa using hu,(estimate 1 (by omega)).trans ?_⟩
    norm_num [dim]

#print axioms choose_blocks
end Cyclic.Orders.Nil.Lower
end
