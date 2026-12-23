import OrdersChartInterpolate

/-! Transpose the common model only at integer inputs.
The row discrepancy lives in the full scaled product. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Rectify (Long Admissible Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    [Fintype J] {π : E →+ G} {R L : ℝ} {N : J → ℕ} {B : ℕ}

variable {X : Type} [AddCommGroup X]

def transpose (g : (J → ℤ) →+ (J → G)) : (J → ℤ) →+ (J → G) where
  toFun x := columns ((evaluate x).comp g)
  map_zero' := by
    funext i
    change evaluate (0 : J → ℤ) (g (Pi.single i 1)) = 0
    simp [evaluate]
  map_add' x y := by
    funext i
    exact evaluate_add x y (g (Pi.single i 1))

omit [Fintype J] in
lemma columns_sub (f g : (J → ℤ) →+ G) : columns (f-g) = columns f - columns g := rfl

end Cyclic.Orders.Joint.Scale
end
