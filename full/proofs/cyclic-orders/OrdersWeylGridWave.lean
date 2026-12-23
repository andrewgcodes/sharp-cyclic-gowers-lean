import DenomScalarKernel
import GowersCore
import OrdersFibreExactFourDefs

/-! A long first progression detects a short rational approximation.
The denominator bound below depends only on the second length. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.WeylGrid
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

open Denom.Scalar (phase phase_neg phase_sub phase_add phase_mul norm_phase chord_lower)

variable {I J : ℕ} {ζ θ : ℝ}

lemma phase_eq (x : ℝ) : e x = phase x := by
  unfold e Denom.Scalar.phase
  push_cast
  congr 1
  ring

def wave (I : ℕ) (x : ℝ) : ℂ := 𝔼 i : Fin I, phase (i.val*x)

lemma wave_neg (I : ℕ) (x : ℝ) : wave I (-x) = conj (wave I x) := by
  simp only [wave, conj_expect, mul_neg, phase_neg]

lemma wave_zero [NeZero I] : wave I 0 = 1 := by
  simp [wave]

lemma wave_chord [NeZero I] (x : ℝ) : ‖wave I x‖ * (I:ℝ) * ‖phase x - 1‖ ≤ 2 := by
  have h : wave I x * (I:ℂ) = ∑ i ∈ range I, phase x ^ i := by
    rw [wave, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne I))]
    simp only [phase_mul]
    exact Fin.sum_univ_eq_sum_range (fun i => phase x ^ i) _
  rw [← Complex.norm_natCast, ← norm_mul, h, ← norm_mul, geom_sum_mul]
  simpa [one_add_one_eq_two] using norm_sub_le (phase x ^ I) 1

lemma wave_bound [NeZero I] [NeZero J] (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ)
    {x : ℝ} (hx : ζ ≤ |x - round x|) : ‖wave I x‖ ≤ 1/(J:ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos J))]
  have h := (mul_le_mul_of_nonneg_left (show 2*ζ ≤ ‖phase x - 1‖ from
    le_trans (by linarith only [hζ,hx] : 2*ζ ≤ 4 * |x - round x|) (chord_lower x))
    (mul_nonneg (norm_nonneg (wave I x)) (Nat.cast_nonneg I))).trans (wave_chord (I:=I) x)
  linarith only [h, mul_le_mul_of_nonneg_left hIJ (norm_nonneg (wave I x))]

def Near (J : ℕ) (ζ θ : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ J ∧ ∃ b : ℤ, |θ - b / (q:ℝ)| ≤ ζ

lemma wave_offdiag [NeZero I] [NeZero J] (hζ : 0 < ζ) (hIJ : (J:ℝ) ≤ I*ζ)
    (hfar : ¬Near J ζ θ) {j k : Fin J} (h : j ≠ k) :
    ‖wave I (((j.val:ℝ)-k.val)*θ)‖ ≤ 1/(J:ℝ) := by
  have aux (j k : Fin J) (hjk : k.val < j.val) :
      ‖wave I (((j.val:ℝ)-k.val)*θ)‖ ≤ 1/(J:ℝ) := by
    let q := j.val-k.val
    have hq : 0 < q := Nat.sub_pos_of_lt hjk
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq
    rw [← Nat.cast_sub hjk.le]
    apply wave_bound hζ hIJ
    by_contra! he
    apply hfar
    refine ⟨q,hq,(Nat.sub_le _ _).trans j.isLt.le,round (q*θ),?_⟩
    have hq0 := Nat.cast_pos (α := ℝ) |>.mpr hq
    nth_rw 1 [← mul_div_cancel_right₀ θ hq0.ne']
    rw [← sub_div, abs_div, abs_of_pos hq0,
      div_le_iff₀ hq0, mul_comm θ]
    exact he.le.trans (le_mul_of_one_le_right hζ.le hq')
  rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun he => h (Fin.ext he)) with hl|hr
  · rw [← neg_sub (k.val:ℝ),neg_mul,wave_neg,Complex.norm_conj]
    exact aux k j hl
  · exact aux j k hr

#print axioms wave_offdiag
end Cyclic.Orders.NearFour.Exact.WeylGrid
end
