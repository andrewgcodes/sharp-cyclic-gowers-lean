import OrdersRadixReadAll

/-! The number of signed digits needed for all integer corrections
is the same sum of depths used for the measurements. A close pair
of measured values and close bounded lifts determines one integer
when the label correction agrees. -/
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


abbrev Row (H : Fin r → Table p n) := Σ i, Fin (H i).rows

def rowVal (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (x : Point (ZMod p)) (j : Row H) :=
  (H j.1).val (pairAt (axis j.1) x) j.2

def rowDepth (H : Fin r → Table p n) (j : Row H) := (H j.1).depth j.2

abbrev RowDigits (H : Fin r → Table p n) := Σ j : Row H, Fin (rowDepth H j + 1)

theorem row_digit_count (H : Fin r → Table p n) :
    Fintype.card (RowDigits H) = ∑ i, ∑ j, ((H i).depth j + 1) := by
  unfold RowDigits
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold Row
  rw [Fintype.sum_sigma]
  rfl

theorem row_bound (hh : ∀ i, Genuine (H i) D (axis i)) (hx : D x) (j : Row H) :
    |rowVal H axis x j| ≤ ((2:ℝ)^n)^(rowDepth H j)/8 :=
  (hh j.1).2 _ (projected_point hx _) _

lemma integer_match {u v a b c : ℝ} {i j : ℤ}
    (hx : u = a + c + i) (hy : v = b + c + j)
    (hu : |u-v| < 1/(100*(2:ℝ)^n)) (ha : |a-b| ≤ 1/4) :
    i = j := by
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hh : 1/(100*(2:ℝ)^n) ≤ 1/100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hl : |((i-j:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    rw [abs_lt] at hu
    rw [abs_le] at ha
    constructor <;> linarith
  have hz : |i-j| < (1:ℤ) := by exact_mod_cast hl
  rw [abs_lt] at hz
  omega

#print axioms row_digit_count
#print axioms row_bound
#print axioms integer_match

end Cyclic.Orders.Joint.Radix
end
