import OrdersRadixRowSplit

/-! Split each integer remainder in the positions already counted
by the measurement depth. The label for the correction may be
independent of the label used for sampling. -/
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
variable {Λ : Type} {label : Point (ZMod p) → Λ}


def RowSplit.digits (R : RowSplit H axis S label) (x : Point (ZMod p))
    (a : RowDigits H) : ℤ :=
  signed (2^n) a.2.val (R.integer x a.1)

def placeWeight (H : Fin r → Table p n) (a : RowDigits H) : ℝ :=
  ((2:ℝ)^n)^a.2.val

theorem RowSplit.digit_bound (R : RowSplit H axis S label) (x : Point (ZMod p))
    (a : RowDigits H) : (R.digits x a).natAbs ≤ 2^n :=
  signed_bound (by positivity) _ _

theorem RowSplit.digits_equal (R : RowSplit H axis S label)
    (hx : S x) (hy : S y) (he : label x = label y) (hc : RowsClose H axis x y)
    (hl : ∀ j, |R.lift x j - R.lift y j| ≤ 1/4) :
    R.digits x = R.digits y := by
  funext a
  rw [RowSplit.digits,RowSplit.digits,R.equal hx hy he hc hl]

theorem RowSplit.recombine (R : RowSplit H axis S label) (hn : 2 ≤ n)
    (hh : ∀ i, Genuine (H i) D (axis i)) (hx : S x) (hd : D x) (j : Row H) :
    (∑ a : Fin (rowDepth H j + 1), placeWeight H ⟨j,a⟩ * (R.digits x ⟨j,a⟩ : ℝ)) =
      (R.integer x j : ℝ) := by
  have hr := R.range hn hx j (row_bound hh hd j)
  simpa only [placeWeight,RowSplit.digits,Nat.cast_pow,Nat.cast_ofNat] using
    NearFour.Exact.Pivot.recombine (R.integer x j) hr

theorem RowSplit.real_value (R : RowSplit H axis S label) (hn : 2 ≤ n)
    (hh : ∀ i, Genuine (H i) D (axis i)) (hx : S x) (hd : D x) (j : Row H) :
    rowVal H axis x j = R.lift x j + R.correction (label x) j +
      ∑ a : Fin (rowDepth H j + 1), placeWeight H ⟨j,a⟩ * (R.digits x ⟨j,a⟩ : ℝ) := by
  rw [R.recombine hn hh hx hd]
  exact R.equation x hx j

#print axioms RowSplit.digit_bound
#print axioms RowSplit.digits_equal
#print axioms RowSplit.recombine
#print axioms RowSplit.real_value

end Cyclic.Orders.Joint.Radix
end
