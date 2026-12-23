import OrdersDropFlagProjection
import OrdersFlagDefs

/-! One-axis propagation for an arbitrary cyclic group. Weighted clusters
reduce the required multiplier set to P−P. The two endpoints may differ. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical Pointwise BigOperators ComplexConjugate
set_option autoImplicit false
open Cluster
variable {p : ℕ} [NeZero p]

theorem one_axis_mixed (P : Finset (ZMod p)) (F G : ZMod p → ℂ) (hf : Bdd F) (hg : Bdd G)
    (w : ZMod p → ℝ) (hw : ∀ ξ ∈ P-P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖)
    (H : ZMod p → ZMod p → ℝ) (hH : ∀ y ξ, 0 ≤ H y ξ ∧ H y ξ ≤ 1) :
    (𝔼 y, ∑ ξ ∈ P, H y ξ * ‖hat (fun x => F (x+y) * conj (G x)) ξ‖^2)^4 ≤
      1024 * (𝔼 y, ∑ ξ ∈ P, (𝔼 z, w z * H (y+z) ξ)^2) := by
  let a := pairing P H (power F G)
  let b := 𝔼 y, ∑ ξ ∈ P, smooth w H y ξ ^2
  have ha : 0 ≤ a := expect_nonneg (fun y _ => sum_nonneg fun ξ _ =>
    mul_nonneg (hH y ξ).1 (sq_nonneg _))
  have hb : 0 ≤ b := expect_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  change a^4 ≤ 1024 * b
  rcases ha.eq_or_lt with h|h
  · rw [←h,zero_pow (by decide : (4:ℕ) ≠ 0)]; positivity
  let D := energy P F G (a/4)
  have ht := retained P F G (a/4) hf hg (by positivity) H hH
  change a/4 * a ≤ 2 * pairing P H D + 2*(a/4)*(a/4) at ht
  have hq : a^2 ≤ 16 * pairing P H D := by linarith only [ht]
  have he : pairing P H D ^2 ≤ 4*b :=
    test P w hw H D (energy_support P F G _) (energy_sq P F G _ hf hg (by positivity))
  linarith only [pow_le_pow_left₀ (sq_nonneg _) hq 2,he]

theorem one_axis (P : Finset (ZMod p)) (F : ZMod p → ℂ) (hf : Bdd F)
    (w : ZMod p → ℝ) (hw : ∀ ξ ∈ P-P, 1/2 ≤ ‖𝔼 y, (w y:ℂ)*chi ξ y‖)
    (H : ZMod p → ZMod p → ℝ) (hH : ∀ y ξ, 0 ≤ H y ξ ∧ H y ξ ≤ 1) :
    (𝔼 y, ∑ ξ ∈ P, H y ξ * ‖hat (fun x => F (x+y) * conj (F x)) ξ‖^2)^4 ≤
      1024 * (𝔼 y, ∑ ξ ∈ P, (𝔼 z, w z * H (y+z) ξ)^2) :=
  one_axis_mixed P F F hf hf w hw H hH

#print axioms one_axis_mixed
#print axioms one_axis
end Cyclic.Orders.Flag
end
