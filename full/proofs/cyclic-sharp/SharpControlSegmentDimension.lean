import SharpControlSegmentSpace
import Mathlib.Data.Nat.Choose.Cast

/-! The dimension obstruction interpolated between successive window
scales. Each signal family is fixed before competitors and accuracy. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord
open scoped BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {r d : ℕ} {δ : ℝ} {f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ}

theorem segment_scale (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ r : ℕ, 1 ≤ r ∧ (1/4:ℝ)^(r+1) < δ ∧ δ ≤ (1/4:ℝ)^r := by
  obtain ⟨r,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hδ (show δ ≤ 1 by linarith)
    (show (0:ℝ) < 1/4 by norm_num) (by norm_num)
  refine ⟨r,?_,h₁,h₂⟩
  by_contra! hr
  rw [show r = 0 by omega,pow_one] at h₁
  exact (not_lt_of_ge hu) h₁

lemma segment_log (hδ : (1/4:ℝ)^(r+1) ≤ δ) (hu : δ ≤ 1) :
    0 ≤ Real.logb 2 (2/δ) ∧ Real.logb 2 (2/δ) ≤ 2*r + 3 := by
  have hpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hb : (2:ℝ) / δ ≤ 2^(2*(r+1)+1) := by
    calc
      _ ≤ 2/(1/4:ℝ)^(r+1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hδ
      _ = _ := by
        rw [one_div,inv_pow,div_inv_eq_mul,pow_succ (2:ℝ),pow_mul]
        norm_num
        ring
  have hl : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  refine ⟨Real.logb_nonneg (by norm_num) ((le_div_iff₀ hpos).mpr (by linarith)),?_⟩
  refine (Real.logb_le_logb_of_le (by norm_num) (by positivity) hb).trans ?_
  rw [Real.logb_pow,hl]
  push_cast
  linarith

theorem segment_dimension (hr : 1 ≤ r) (hδ : (1/4:ℝ)^(r+1) ≤ δ) (hu : δ ≤ 1)
    (hd : dim r ≤ 1+3*d) : (Real.logb 2 (2/δ))^2 ≤ 25*d := by
  obtain ⟨hl,hb⟩ := segment_log hδ hu
  have he : (dim r:ℝ) ≤ 1+3*d := by exact_mod_cast hd
  rw [dimension,Nat.cast_add,Nat.cast_choose_two] at he
  push_cast at he
  refine (pow_le_pow_left₀ hl hb 2).trans ?_
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith only [h,he,sq_nonneg ((r:ℝ)-1)]

theorem SegmentCancel.lower (hc : SegmentCancel (dim r) f) (hr : 1 ≤ r)
    (hδ : (1/4:ℝ)^(r+1) ≤ δ) (hu : δ ≤ 1) (M : ℕ) (L : ℝ≥0) (η : ℝ) (he : 0 < η) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, ∀ G : Model d, G.PresentationHeight M →
        ∀ g : ℤ → Vec d, G.Curve g → ∀ F : G.Space → ℂ,
          (∀ x, ‖F x‖ ≤ 1) → G.WordLipschitz L F →
            η ≤ ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ →
              (Real.logb 2 (2/δ))^2 ≤ 25*d := by
  obtain ⟨P,hP⟩ := hc.word M L (η/2) (half_pos he)
  refine ⟨P,?_⟩
  intro p _ hp hlt d G hG g hg F hF hl hc'
  apply segment_dimension hr hδ hu
  by_contra! hd
  exact (not_lt_of_ge (hc'.trans (hP p hp hlt d hd G hG g hg F hF hl))) (half_lt_self he)

#print axioms segment_scale
#print axioms segment_dimension
#print axioms SegmentCancel.lower
end Cyclic.Sharp.Obstruction
