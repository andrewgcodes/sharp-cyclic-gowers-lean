import U3GowersGraph
import U3DescentDefs

/-! Averaging squares, with the predictor distribution fixed on each row.
An incorrect guess contributes a sum of nonnegative terms. -/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

variable {ι : Type} {m d : ℕ}

def pairTerm (F : ZMod p → ℂ) (b y : ZMod p) := F (y+b) * conj (F b)
def mix (s : Finset ι) (ν : ZMod p → ι → ℝ) (B : ι → ZMod p → ZMod p → ℂ)
    (b a y : ZMod p) := ∑ i ∈ s, (ν a i : ℂ) * pairTerm (B i a) b y

def realMix (s : Finset ι) (ν : ZMod p → ι → ℝ) (B : ι → ZMod p → ZMod p → ℂ)
    (b a y : ZMod p) := (mix s ν B b a y).re

omit [NeZero p] in
theorem pair_bound {F : ZMod p → ℂ} (hf : ∀ t, ‖F t‖ ≤ 1) (b y : ZMod p) :
    ‖pairTerm F b y‖ ≤ 1 := by
  rw [pairTerm,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

omit [NeZero p] in
theorem mix_unit {s : Finset ι} {ν : ZMod p → ι → ℝ} {B : ι → ZMod p → ZMod p → ℂ}
    (hν : ∀ a i, 0 ≤ ν a i) (ht : ∀ a, ∑ i ∈ s, ν a i = 1)
    (hB : ∀ i a y, ‖B i a y‖ ≤ 1) (b a y : ZMod p) : ‖mix s ν B b a y‖ ≤ 1 := by
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (ht a).le
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν a i)]
  exact mul_le_of_le_one_right (hν _ _) (pair_bound (hB _ _) _ _)

theorem pair_avg (F : ZMod p → ℂ) (y : ZMod p) :
    (𝔼 b, pairTerm F b y) = autocorr F y := by
  exact expect_congr rfl fun b _ => by rw [pairTerm, mul_comm,add_comm y b]

theorem pair_hat (F : ZMod p → ℂ) (ξ : ZMod p) :
    (𝔼 y, chi ξ y * conj (autocorr F y)) = (↑(‖hat F ξ‖^2) : ℂ) := by
  have h := congrArg (starRingEnd ℂ) (hat_autocorr F ξ)
  simp only [hat,conj_expect, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at h
  simpa only [hat,mul_comm (chi ξ _)] using h

theorem one_pair (f : ZMod p → ℝ) (a : ZMod p) (F : ZMod p → ℂ) :
    (𝔼 b, 𝔼 y, (↑(square f a y) : ℂ) * conj (pairTerm F b y)) =
      ↑(∑ ξ, mass f a ξ * ‖hat F ξ‖^2) := by
  rw [expect_comm]
  simp only [← mul_expect, ← conj_expect, pair_avg, square_expansion, sum_mul, expect_sum_comm,
    mul_assoc, ← mul_expect, pair_hat, Complex.ofReal_sum, Complex.ofReal_mul]

theorem average_squares (f : ZMod p → ℝ) (s : Finset ι)
    (ν : ZMod p → ι → ℝ) (B : ι → ZMod p → ZMod p → ℂ) (a : ZMod p) :
    (𝔼 b, 𝔼 y, (↑(square f a y) : ℂ) * conj (mix s ν B b a y)) =
      ↑(∑ i ∈ s, ν a i * ∑ ξ, mass f a ξ * ‖hat (B i a) ξ‖^2) := by
  have he (y b i) :
      (↑(square f a y) : ℂ) * conj ((ν a i : ℂ) * pairTerm (B i a) b y) =
        (ν a i : ℂ) * ((↑(square f a y) : ℂ) * conj (pairTerm (B i a) b y)) := by
    rw [map_mul,Complex.conj_ofReal]; ring
  simp only [mix,map_sum,mul_sum,he,expect_sum_comm]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, Complex.ofReal_mul, ← one_pair]
  simp only [mul_expect]

theorem correct_hat {F : ZMod p → ℂ} {ξ : ZMod p} {h : ZMod p → ℝ}
    (he : ∀ y, F y = (h y:ℂ) * chi ξ y) :
    ‖hat F ξ‖^2 = (𝔼 y, h y)^2 := by
  have he' : hat F ξ = ↑(𝔼 y, h y) := by
    rw [hat,Complex.ofReal_expect]
    refine expect_congr rfl fun y _ => ?_
    rw [he,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,
      Complex.ofReal_one,mul_one]
  rw [he',Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem real_squares (f : ZMod p → ℝ) (s : Finset ι)
    (ν : ZMod p → ι → ℝ) (B : ι → ZMod p → ZMod p → ℂ) (a : ZMod p) :
    (𝔼 b, 𝔼 y, square f a y * realMix s ν B b a y) =
      ∑ i ∈ s, ν a i * ∑ ξ, mass f a ξ * ‖hat (B i a) ξ‖^2 := by
  simpa only [Complex.re_expect,Complex.re_ofReal_mul,Complex.conj_re,Complex.ofReal_re,
    realMix] using congrArg Complex.re (average_squares f s ν B a)

theorem select_shift {f : ZMod p → ℝ} {D : Finset (ZMod p)}
    {v : ZMod p → ι} {ξ : ZMod p → ZMod p}
    {ν : ZMod p → ι → ℝ} {B : ι → ZMod p → ZMod p → ℂ} {h : ZMod p → ℝ}
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hν : ∀ a i, 0 ≤ ν a i)
    (hs : γ ≤ 𝔼 a, if a ∈ D then ν a (v a) else 0)
    (hm : ∀ a ∈ D, α ≤ mass f a (ξ a)) (hh : β ≤ 𝔼 y, h y)
    (he : ∀ a ∈ D, ∀ y, B (v a) a y = (h y : ℂ) * chi (ξ a) y)
    [DecidableEq ι] :
    ∃ b, γ * (α * β^2) ≤
      𝔼 a, 𝔼 y, square f a y * realMix (D.image v) ν B b a y := by
  have hl : γ * (α * β^2) ≤
      𝔼 b, 𝔼 a, 𝔼 y, square f a y * realMix (D.image v) ν B b a y := by
    apply le_trans (mul_le_mul_of_nonneg_right hs (by positivity))
    rw [expect_mul,expect_comm]
    refine expect_le_expect fun a _ => ?_
    rw [real_squares]
    have hn (i : ι) : 0 ≤ ν a i * ∑ c, mass f a c * ‖hat (B i a) c‖^2 :=
      mul_nonneg (hν _ _) (sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _ _) (sq_nonneg _))
    by_cases ha : a ∈ D
    · rw [if_pos ha]
      apply le_trans _ (single_le_sum (fun i _ => hn i) (mem_image_of_mem v ha))
      apply mul_le_mul_of_nonneg_left _ (hν _ _)
      apply le_trans _ (single_le_sum (f := fun c => mass f a c * ‖hat (B (v a) a) c‖ ^ 2)
        (fun _ _ => mul_nonneg (mass_nn _ _ _) (sq_nonneg _)) (mem_univ (ξ a)))
      rw [correct_hat (he a ha)]
      exact mul_le_mul (hm a ha) (pow_le_pow_left₀ hβ hh _) (sq_nonneg _) (mass_nn _ _ _)
    · rw [if_neg ha, zero_mul]
      exact sum_nonneg fun i _ => hn i
  obtain ⟨b,_,hb⟩ := exists_le_of_le_expect univ_nonempty hl
  exact ⟨b,hb⟩

#print axioms average_squares
#print axioms select_shift
end Cyclic.U3.Analytic
