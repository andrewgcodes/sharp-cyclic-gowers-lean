import OrdersRadixRowInteger

/-! Keep the actual integer remainder of each measured row.
The cut lift and label correction are separate, so the integer need
not be included in the label or supplied to the comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open NearFour.Exact.Pivot (signed signed_bound recombine)
variable {K L : ℕ} {x y : Point (ZMod p)}


variable {Λ : Type}

structure RowSplit (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (S : Point (ZMod p) → Prop) (label : Point (ZMod p) → Λ) where
  lift : Point (ZMod p) → Row H → ℝ
  correction : Λ → Row H → ℝ
  integer : Point (ZMod p) → Row H → ℤ
  lift_bound : ∀ x, S x → ∀ j, |lift x j| ≤ 2
  correction_bound : ∀ c j, |correction c j| ≤ 1/2
  equation : ∀ x, S x → ∀ j,
    rowVal H axis x j = lift x j + correction (label x) j + (integer x j : ℝ)

variable {label : Point (ZMod p) → Λ}

theorem RowSplit.equal (R : RowSplit H axis S label)
    (hx : S x) (hy : S y) (he : label x = label y) (hc : RowsClose H axis x y)
    (hl : ∀ j, |R.lift x j - R.lift y j| ≤ 1/4) :
    R.integer x = R.integer y := by
  funext j
  have h := R.equation x hx j
  rw [he] at h
  exact integer_match (n:=n) h (R.equation y hy j) (hc j.1 j.2) (hl j)

theorem RowSplit.range (R : RowSplit H axis S label) (hn : 2 ≤ n)
    (hx : S x) (j : Row H)
    (hv : |rowVal H axis x j| ≤ ((2:ℝ)^n)^(rowDepth H j)/8) :
    (R.integer x j).natAbs < (2^n)^(rowDepth H j+1) := by
  have hb : (4:ℝ) ≤ 2^n := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hm : 1 ≤ ((2:ℝ)^n)^(rowDepth H j) := one_le_pow₀ (by linarith)
  have hp := mul_le_mul_of_nonneg_left hb (zero_le_one.trans hm)
  have he := R.equation x hx j
  have hl := R.lift_bound x hx j
  have hc := R.correction_bound (label x) j
  have hi : |(R.integer x j:ℝ)| < ((2:ℝ)^n)^(rowDepth H j+1) := by
    rw [pow_succ,abs_lt]
    rw [abs_le] at hv hl hc
    constructor <;> linarith
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at hi
  exact_mod_cast hi

#print axioms RowSplit.equal
#print axioms RowSplit.range

end Cyclic.Orders.Joint.Radix
end
