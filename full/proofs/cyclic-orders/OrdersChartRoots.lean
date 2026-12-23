import OrdersChartLaw
import OrdersActivationReduction
import OrdersDriftBundle

/-! The scalar projected target has all positive integer roots.
Its real discrete input remains injective and the short vector
errors use only the connected part. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open NearFour (Vec)
open NearFour.Slope (Y Gap)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}

theorem roots (g : Space U W) (m : ℕ) (hm : 1 ≤ m) :
    ∃ f, m • f = g := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (relations U W) g
  refine ⟨project U W ((m:ℝ)⁻¹ • x),?_⟩
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt hm))]
  exact hx

#print axioms roots
end Cyclic.Orders.Joint.Drift
end
