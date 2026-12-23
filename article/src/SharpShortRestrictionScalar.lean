import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weighted restriction. The overlap itself supplies the weight in
Cauchy–Schwarz. Clearing denominators in the pointwise square avoids
any choice of a level set or any lower bound on a support measure. -/

noncomputable section
namespace Cyclic.Sharp.Restriction
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] {ρ ε R s v c h : ℝ}

lemma pointwise (R ε : ℝ) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) (hc : v ≤ c) (hh : ρ*v ≤ h) :
    (2*ρ*ε*R^2) * (v*s) ≤ (ρ*ε^2)*c + R^4*(h*s^2) := by
  have h₁ := mul_nonneg (mul_nonneg hρ hv) (sq_nonneg (ε - R^2*s))
  have h₂ := mul_le_mul_of_nonneg_left hc (show 0 ≤ ρ*ε^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ R^4*s^2 by positivity)
  linarith only [h₁,h₂,h₃]

/-- The two nonnegative majorants may be supplied by any measure model.
No norm bound on SB is needed. Only its pairing with S must be positive. -/
theorem weighted (μ : Measure X) (S SB c h : X → ℝ) {M : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ SB x) (h₁ : ∀ᵐ x ∂μ, SB x ≤ c x) (h₂ : ∀ᵐ x ∂μ, ρ*SB x ≤ h x)
    (ic : Integrable c μ) (ih : Integrable (fun x => h x * S x^2) μ)
    (hc : (∫ x, c x ∂μ) ≤ R^2)
    (hh : (∫ x, h x * S x^2 ∂μ) ≤ R^2*M)
    (hp : ε ≤ ∫ x, SB x * S x ∂μ) :
    ρ*ε^2/R^4 ≤ M := by
  have ip : Integrable (fun x => SB x * S x) μ := by
    by_contra hn
    rw [integral_undef hn] at hp
    exact hε.not_ge hp
  have hi := integral_mono_ae (ip.const_mul (2*ρ*ε*R^2))
    ((ic.const_mul (ρ*ε^2)).add (ih.const_mul (R^4))) (by
      filter_upwards [hpos,h₁,h₂] with x hx hcx hhx
      exact pointwise R ε hρ.le hx hcx hhx)
  simp only [Pi.add_apply] at hi
  rw [integral_add (ic.const_mul _) (ih.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at hi
  have h₃ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*ρ*ε*R^2)
  have h₄ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ ρ*ε^2)
  have h₅ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ R^4)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^2)
  linarith only [h₃,h₄,h₅,hi]

#print axioms weighted
end Cyclic.Sharp.Restriction
end
