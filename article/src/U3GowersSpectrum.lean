import GowersOrthogonality
import GowersDiagonal

/-! Fourier conventions and the selected graph. The row parameter is a,
the variable transformed in each row is y. -/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

def row (f : ZMod p → ℝ) (a x : ZMod p) := f x * f (x+a)
def square (f : ZMod p → ℝ) (a y : ZMod p) := autocorrR (row f a) y
def mass (f : ZMod p → ℝ) (a ξ : ZMod p) := spectrum (row f a) ξ

omit [NeZero p] in
theorem row_unit {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (a x : ZMod p) :
    |row f a x| ≤ 1 := by
  rw [row, abs_mul]
  exact mul_le_one₀ (hf _) (abs_nonneg _) (hf _)

theorem mass_nn (f : ZMod p → ℝ) (a ξ : ZMod p) : 0 ≤ mass f a ξ := sq_nonneg _

theorem mass_sum {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (a : ZMod p) :
    (∑ ξ, mass f a ξ) ≤ 1 := spectrum_le_one (row_unit hf a)

theorem mass_one {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (a ξ : ZMod p) :
    mass f a ξ ≤ 1 :=
  (single_le_sum (s := univ) (fun b _ => mass_nn f a b) (mem_univ ξ)).trans (mass_sum hf a)

theorem square_comm (f : ZMod p → ℝ) (a y : ZMod p) : square f a y = square f y a := by
  unfold square autocorrR row
  refine expect_congr rfl fun x _ => ?_
  rw [add_right_comm x y a]
  ring

theorem square_expansion (f : ZMod p → ℝ) (a y : ZMod p) :
    (↑(square f a y) : ℂ) = ∑ ξ, (↑(mass f a ξ) : ℂ) * chi ξ y := by
  rw [square, autocorrR_cast]
  exact autocorr_expansion _ _

theorem square_hat (f : ZMod p → ℝ) (a ξ : ZMod p) :
    hat (fun y => ↑(square f a y)) ξ = ↑(mass f a ξ) := hat_autocorrR _ _

theorem row_peaks {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (a : ZMod p) :
    ∃ ξ, U 2 (delta a (fun x => ↑(f x))) ^ 4 ≤ mass f a ξ := by
  have h : delta a (fun x => (↑(f x) : ℂ)) = fun x => ↑(row f a x) := by
    funext x; simp [delta, row]
  rw [h]
  obtain ⟨ξ,hξ⟩ := U2_correlation (f := fun x => ↑(row f a x)) (fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact row_unit hf _ _)
  refine ⟨ξ,?_⟩
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hξ 2

theorem peaks {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hu : δ ≤ U 3 (fun x => ↑(f x))) :
    ∃ (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p), δ^8/2 * p ≤ A.card ∧
      ∀ a ∈ A, δ^8/2 ≤ mass f a (ξ a) := by
  choose ξ hξ using row_peaks hf
  let A := univ.filter (fun a => δ^8/2 ≤ mass f a (ξ a))
  have h1 : δ^8 ≤ 𝔼 a, mass f a (ξ a) := by
    apply le_trans (pow_le_pow_left₀ hδ.le hu 8)
    apply le_trans _ (expect_le_expect (s := univ) (fun a _ => hξ a))
    exact (U_succ (d := 2) (by decide) _).le
  have he (a : ZMod p) : mass f a (ξ a) ≤ (if a ∈ A then (1:ℝ) else 0) + δ^8/2 := by
    by_cases ha : a ∈ A
    · rw [if_pos ha]
      exact le_add_of_le_of_nonneg (mass_one hf _ _) (by positivity)
    · rw [if_neg ha, zero_add]
      exact le_of_not_ge (fun hh => ha (mem_filter.mpr ⟨mem_univ _, hh⟩))
  have h2 := h1.trans (expect_le_expect fun a _ => he a)
  rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
    ZMod.card,sum_boole,filter_mem_eq_inter,univ_inter] at h2
  refine ⟨A,ξ,?_,fun a ha => (mem_filter.mp ha).2⟩
  exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))).mp (by linarith)

theorem hat_U2 (R : ZMod p → ℂ) (b : ZMod p) : ‖hat R b‖ ≤ U 2 R := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (U_nonneg _ _) (show (4:ℕ) ≠ 0 by decide)).mp
  rw [U2_fourth]
  exact single_le_sum (f := fun a => ‖hat R a‖^4) (fun _ _ => by positivity) (mem_univ b)

theorem spectral_bound {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (R : ZMod p → ℂ)
    (y : ZMod p) : ‖𝔼 a, R a * (square f a y : ℂ)‖ ≤ U 2 R := by
  have he : (𝔼 a, R a * (square f a y : ℂ)) =
      ∑ b, (↑(mass f y b) : ℂ) * hat R (-b) := by
    have hh (a : ZMod p) := (congrArg Complex.ofReal (square_comm f a y)).trans
      (square_expansion f y a)
    simp only [hh, mul_sum, expect_sum_comm, hat, mul_expect, chi_neg_left, starRingEnd_apply,
      star_star]
    exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring
  rw [he]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_of_le_one_left (U_nonneg 2 R) (mass_sum hf y))
  rw [sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mass_nn _ _ _)]
  exact mul_le_mul_of_nonneg_left (hat_U2 _ _) (mass_nn _ _ _)

theorem graph_mean (f : ZMod p → ℝ) (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    (𝔼 y, 𝔼 a, graphPhase (· ∈ A) ξ y a * (square f a y : ℂ)) =
      ↑(𝔼 a, if a ∈ A then mass f a (ξ a) else 0) := by
  rw [expect_comm,Complex.ofReal_expect]
  refine expect_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · have h (y : ZMod p) : graphPhase (· ∈ A) ξ y a = conj (chi (ξ a) y) := if_pos ha
    simp only [h, if_pos ha, mul_comm (conj _)]
    exact square_hat _ _ _
  · have h (y : ZMod p) : graphPhase (· ∈ A) ξ y a = 0 := if_neg ha
    simp [h, ha]

theorem graph_moment {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {A : Finset (ZMod p)} {ξ : ZMod p → ZMod p} {η : ℝ} (hη : 0 ≤ η)
    (ha : η * p ≤ A.card) (hm : ∀ a ∈ A, η ≤ mass f a (ξ a)) :
    η^8 ≤ 𝔼 y, U 2 (graphPhase (· ∈ A) ξ y)^4 := by
  have he : η^2 ≤ 𝔼 a, if a ∈ A then mass f a (ξ a) else 0 := by
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,← sum_filter,filter_mem_eq_inter,univ_inter,
      le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))]
    apply le_trans _ (sum_le_sum hm)
    rw [sum_const,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right ha hη]
  have hlow : η^2 ≤ 𝔼 y, U 2 (graphPhase (· ∈ A) ξ y) := by
    apply le_trans _ (expect_le_expect (s := univ) (fun y _ =>
      spectral_bound hf (graphPhase (· ∈ A) ξ y) y))
    apply le_trans _ (RCLike.norm_expect_le (K := ℂ))
    rw [graph_mean,Complex.norm_real,Real.norm_eq_abs]
    exact he.trans (le_abs_self _)
  rw [show (8:ℕ) = 2*4 by rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hlow 4).trans
    (expect_power _ (fun _ => U_nonneg _ _) (by decide))

#print axioms peaks
#print axioms graph_moment
end Cyclic.U3.Analytic
