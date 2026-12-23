import OrdersCrossingBound
import GowersSlots

/-! Orient the square of each coefficient before
applying the Gram inequality. The tensor factorization can
use an arbitrary auxiliary probability space with the
uniform finite law. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open NearFour.Exact.Weyl (exchange expand_weighted form gram_square orient orient_norm orient_mul)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]
  {w : T → ℝ} {a : T → ℂ} (K : T → T → ℂ)


variable {Y : Type} [Fintype Y] [Nonempty Y] [Nonempty X]

theorem fourth (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) ≤ 1)
    (U : T → Y → ℂ) (f : Y → ℂ) (hf : Bdd f)
    (F : T → X → ℂ) (hF : ∀ i x, ‖F i x‖ ≤ 1)
    (he : ∀ i j, gramEntry U i j ^ 2 = K i j * gramEntry F i j) :
    (𝔼 i, w i * ‖𝔼 y, U i y * f y‖^2)^4 ≤ score K w F := by
  let H := fun i => 𝔼 y, U i y * f y
  let a := fun i => (w i:ℂ) * orient (H i)
  have ha (i) : ‖a i‖ ≤ w i := by
    rw [show a i = _ * _ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
    exact mul_le_of_le_one_right (hw i) (orient_norm _)
  have halign : (𝔼 i, a i * (𝔼 y, U i y * f y)^2) =
      (↑(𝔼 i, w i * ‖H i‖^2) : ℂ) := by
    rw [Complex.ofReal_expect]
    refine expect_congr rfl fun i _ => ?_
    change (w i:ℂ) * orient (H i) * H i ^ 2 = _
    rw [mul_assoc,orient_mul,Complex.ofReal_mul]
  have hp : 0 ≤ 𝔼 i, w i * ‖H i‖^2 :=
    expect_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hl := gram_square U a f hf
  rw [halign,Complex.norm_real,Real.norm_of_nonneg hp] at hl
  unfold gramEntry at he
  simp only [he] at hl
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hl 2).trans (retained K hw hm ha F hF)

#print axioms fourth

end Cyclic.Orders.Joint.Crossing
end
