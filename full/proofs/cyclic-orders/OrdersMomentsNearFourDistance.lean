import OrdersMomentsNearFourBasic

/-! The empirical root-mean-square distance is a pseudometric. Keeping
the square through sampling and using the triangle inequality here
avoids any division by distances. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {S : Type} [Fintype S]

lemma sqDist_nonneg (φ ψ : S → ℂ) : 0 ≤ sqDist φ ψ :=
  expect_nonneg fun _ _ => sq_nonneg _

lemma distance_sq (φ ψ : S → ℂ) : distance φ ψ ^ 2 = sqDist φ ψ :=
  Real.sq_sqrt (sqDist_nonneg φ ψ)

lemma distance_self (φ : S → ℂ) : distance φ φ = 0 := by
  simp [distance,sqDist]

lemma distance_comm (φ ψ : S → ℂ) : distance φ ψ = distance ψ φ := by
  unfold distance sqDist
  congr 1
  exact expect_congr rfl fun i _ => by rw [norm_sub_rev]

lemma distance_cross (φ ψ χ : S → ℂ) :
    (𝔼 s, ‖φ s - ψ s‖ * ‖ψ s - χ s‖) ≤ distance φ ψ * distance ψ χ := by
  apply le_of_sq_le_sq _ (mul_nonneg (distance_nonneg _ _) (distance_nonneg _ _))
  rw [mul_pow,distance_sq,distance_sq]
  exact expect_mul_sq_le_sq_mul_sq _ _ _

theorem distance_triangle (φ ψ χ : S → ℂ) :
    distance φ χ ≤ distance φ ψ + distance ψ χ := by
  apply le_of_sq_le_sq _ (add_nonneg (distance_nonneg _ _) (distance_nonneg _ _))
  rw [distance_sq,add_sq,distance_sq,distance_sq]
  calc
    _ ≤ 𝔼 s, (‖φ s - ψ s‖^2 + 2 * (‖φ s - ψ s‖ * ‖ψ s - χ s‖) + ‖ψ s - χ s‖^2) := by
      apply expect_le_expect
      intro s _
      rw [← mul_assoc,← add_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ _ := by
      rw [expect_add_distrib,expect_add_distrib,← mul_expect,mul_assoc (2:ℝ)]
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (distance_cross _ _ _) (by norm_num))) le_rfl

variable [Nonempty S]

lemma distance_le {φ ψ : S → ℂ} {d : ℝ} (h : ∀ s, ‖φ s - ψ s‖ ≤ d) :
    distance φ ψ ≤ d := by
  have hd := (norm_nonneg _).trans (h (Classical.arbitrary S))
  apply le_of_sq_le_sq _ hd
  rw [distance_sq]
  exact expect_le univ_nonempty (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (h s) _)

lemma score_lip {g : S → ℝ} (hg : ∀ s, |g s| ≤ 1) (φ ψ : S → ℂ) :
    |score g φ - score g ψ| ≤ distance φ ψ := by
  have hs : (𝔼 s, ‖φ s - ψ s‖) ≤ distance φ ψ := by
    apply le_of_sq_le_sq _ (distance_nonneg φ ψ)
    rw [distance_sq]
    simpa only [sqDist,mul_one,one_pow,Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun s => ‖φ s - ψ s‖) (fun _ => (1:ℝ))
  unfold score
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ((expect_le_expect ?_).trans hs)
  intro s _
  rw [← mul_sub,abs_mul,← Complex.sub_re]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg s)).trans (Complex.abs_re_le_norm _)

#print axioms distance_triangle
#print axioms score_lip
end Cyclic.Orders.NearFour.Selector
end
