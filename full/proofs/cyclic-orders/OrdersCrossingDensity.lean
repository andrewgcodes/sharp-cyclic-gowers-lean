import OrdersCrossingPlaneBound
import OrdersCoefficientsFlagTranslate

/-! Normalize counting measure in the frequency
coordinate as a weight on the uniform plane. Bounded rows
give a subprobability measure by Parseval. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)


def spectral (z : Plane p) : ℝ := p * ‖hat (g z.1) z.2‖^2

lemma spectral_nonneg (z : Plane p) : 0 ≤ spectral g z := by
  unfold spectral
  positivity

lemma plane_sum (U : Plane p → ℝ) :
    (𝔼 z, (p:ℝ) * U z) = 𝔼 x, ∑ k, U (x,k) := by
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun x _ => ?_
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,← mul_sum,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]

lemma complex_plane_sum (U : Plane p → ℂ) :
    (𝔼 z, (p:ℂ) * U z) = 𝔼 x, ∑ k, U (x,k) := by
  rw [expect_prod]
  refine expect_congr rfl fun x _ => ?_
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,← mul_sum,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]

set_option maxHeartbeats 800000 in
theorem spectral_total (hg : ∀ x, Bdd (g x)) : (𝔼 z, spectral g z) ≤ 1 := by
  refine (plane_sum (p:=p) (fun z => ‖hat (g z.1) z.2‖^2)).trans_le ?_
  exact expect_le univ_nonempty fun x _ => Gowers.spectrum_mass (f:=g x) (hg x)

#print axioms spectral_nonneg
#print axioms plane_sum
#print axioms complex_plane_sum
#print axioms spectral_total

end Cyclic.Orders.Joint.Crossing
end
