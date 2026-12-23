import OrdersRadixRowDigits

/-! The full signed list is shared by every weighted row sum.
A comparison that controls the measured values and bounded lifts
fixes all digits at once without adding them to either label. -/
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


theorem RowSplit.weighted (R : RowSplit H axis S label) (hn : 2 ≤ n)
    (hh : ∀ i, Genuine (H i) D (axis i)) (hx : S x) (hd : D x) (f : Row H → ℝ) :
    (∑ j, f j * rowVal H axis x j) =
      (∑ j, f j * R.lift x j) + (∑ j, f j * R.correction (label x) j) +
      ∑ a : RowDigits H, (R.digits x a : ℝ) * (f a.1 * placeWeight H a) := by
  conv_rhs =>
    arg 2
    rw [Fintype.sum_sigma]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [R.real_value hn hh hx hd j,mul_add,mul_add,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun a _ => ?_)
  ring

theorem FamilyRows.decides (Q : FamilyRows U C L K H axis S)
    (R : RowSplit H axis S label) (hx : S x) (hy : S y)
    (he : label x = label y) (hq : Q.label x = Q.label y)
    (hn : Q.family.Near (eps (L*n)) x y)
    (hl : ∀ j, |R.lift x j - R.lift y j| ≤ 1/4) :
    R.digits x = R.digits y :=
  R.digits_equal hx hy he (Q.compare _ _ hx hy hq hn) hl

theorem FamilyRows.digit_budget (Q : FamilyRows U C L K H axis S)
    (R : RowSplit H axis S label)
    (hw : (∑ i, ∑ j, ((H i).depth j + 1)) ≤ U*n^2) :
    Fintype.card (RowDigits H) ≤ U*n^2 ∧
    (∀ x a, (R.digits x a).natAbs ≤ 2^n) ∧
    ∀ x y, S x → S y → label x = label y → Q.label x = Q.label y →
      Q.family.Near (eps (L*n)) x y →
      (∀ j, |R.lift x j - R.lift y j| ≤ 1/4) → R.digits x = R.digits y :=
  ⟨(row_digit_count H).le.trans hw,R.digit_bound,
    fun _ _ hx hy he hq hc hl => Q.decides R hx hy he hq hc hl⟩

#print axioms RowSplit.weighted
#print axioms FamilyRows.decides
#print axioms FamilyRows.digit_budget

end Cyclic.Orders.Joint.Radix
end
