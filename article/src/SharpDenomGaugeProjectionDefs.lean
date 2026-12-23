import SharpDenomGaugeLinear

/-! A real quotient chart of the rational passive kernel. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))


def realSpace {m : ℕ} (T : Submodule ℚ (VecQ m)) :=
  Submodule.span ℝ (realQ '' (T : Set (VecQ m)))

structure PassiveProjection (Tf : Submodule ℚ (VecQ (count G 1))) (k : ℕ) where
  pr : Horiz G →ₗ[ℝ] Vec k
  lift : Vec k →ₗ[ℝ] Horiz G
  pr_rat : ∀ x, ∃ y, pr (realQ x) = realQ y
  lift_rat : ∀ x, ∃ y, lift (realQ x) = realQ y
  right : ∀ x, pr (lift x) = x
  in_kernel : ∀ x, lift x ∈ kernel G χ
  vanishes : ∀ x ∈ realSpace Tf, pr x = 0
  residual : ∀ x ∈ kernel G χ, x - lift (pr x) ∈ realSpace Tf

end Cyclic.Sharp.Vertical
end
