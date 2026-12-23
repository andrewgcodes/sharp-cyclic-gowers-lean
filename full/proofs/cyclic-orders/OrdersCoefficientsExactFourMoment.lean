import OrdersCoefficientsExactFourTest
import OrdersReturnProb
import U3GowersEnergy

/-! A weighted fourth moment for the graph of the chosen row
frequencies. The second use of positivity is in the other coordinate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n d b k : ℕ} [NeZero p] {f : ZMod p → ℂ} {P : Finset (ZMod p)}
  {D : ZMod p → Prop} {ξ : ZMod p → ZMod p} {w : ZMod p → ℝ} {U₀ : Fin d → ZMod p}

namespace Spectral

lemma fourth {X : Type} [Fintype X] [Nonempty X] (w v : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h : (𝔼 x, w x) = 1) :
    (𝔼 x, w x*v x)^4 ≤ 𝔼 x, w x*(v x)^4 := by
  let μ : Law X := {
    mass := fun x => w x / Fintype.card X
    nn := fun x => div_nonneg (hw x) (by positivity)
    total := by rw [← sum_div,← Fintype.expect_eq_sum_div_card,h] }
  have he (g : X → ℝ) : (𝔼 x, w x*g x) = μ.avg g := by
    rw [Fintype.expect_eq_sum_div_card,Law.avg]
    simp only [μ,div_mul_eq_mul_div,← sum_div]
  rw [he,he (fun x => v x^4),show 4=2*2 from rfl,pow_mul]
  have hs := μ.avg_sq v
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) hs 2)
  simpa only [pow_mul] using μ.avg_sq (fun x => v x^2)

lemma test_bound (hf : Bdd f) (R : ZMod p → ℂ) (t : ZMod p) :
    ‖𝔼 a, R a * rowTest f a t‖ ≤ U 2 R := by
  have he : (𝔼 a, R a * rowTest f a t) =
      ∑ b, (↑(‖hat (delta t f) b‖^2):ℂ) * hat R (-b) := by
    simp only [rowTest_left,autocorr_expansion,mul_sum,expect_sum_comm,hat,mul_expect,
      chi_neg_left,starRingEnd_apply,star_star]
    exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_of_le_one_left (U_nonneg 2 R) (spectrum_mass (delta_unit hf t)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (U3.Analytic.hat_U2 _ _) (sq_nonneg _)

lemma test_to_U (hf : Bdd f) (D : ZMod p → Prop) (ξ : ZMod p → ZMod p) (t : ZMod p) :
    (𝔼 a, if D a then rowTest f a t * chi (-ξ a) t else 0).re ≤
      U 2 (graphPhase D ξ t) := by
  have he (a) : (if D a then rowTest f a t * chi (-ξ a) t else 0) =
      graphPhase D ξ t a * rowTest f a t := by
    by_cases h : D a <;> simp only [graphPhase,h,if_true,if_false,chi_neg_left,zero_mul,mul_comm]
  simp only [he]
  exact (Complex.re_le_norm _).trans (test_bound hf _ _)

theorem moment (hf : Bdd f) (hD : eps n ≤ Cube.pr D) (h : RowMass n D f ξ P)
    (hw : Kernel U₀ b k w) (hp : ∀ x ∈ P, InBox U₀ b x) :
    eps ((n+1+n)*4) ≤ 𝔼 t, w t * U 2 (graphPhase D ξ t)^4 := by
  have hlow := h.test (S := D) (fun _ => id) w hw.fourier (fun i hi => hw.high i (hp i hi))
  rw [Complex.re_expect] at hlow
  simp only [Complex.re_ofReal_mul] at hlow
  have hh : eps (n+1+n) ≤ 𝔼 t, w t * U 2 (graphPhase D ξ t) := by
    rw [Return.eps_add,show eps (n+1) = eps n/2 by rw [eps,eps,pow_succ,div_mul_eq_div_div]]
    exact (mul_le_mul_of_nonneg_left hD (div_nonneg (eps_pos n).le (by norm_num))).trans
      (hlow.trans (expect_le_expect fun t _ =>
        mul_le_mul_of_nonneg_left (test_to_U hf D ξ t) (hw.pos t).le))
  rw [eps_pow]
  exact (pow_le_pow_left₀ (eps_pos _).le hh _).trans
    (fourth w _ (fun i => (hw.pos i).le) hw.mean)

#print axioms moment
end Spectral
end Cyclic.Orders.NearFour.Exact
end
