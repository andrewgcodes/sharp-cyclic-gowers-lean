import OrdersHeightWidths

/-! The square of the total pair width and the product
of the unary and pair widths both fit the cubic budget.
Only the constant depends on the sheet bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset Gowers
open Gowers.Glue (unit X)
open NearFour (Freiman)
open Response (Point Separate3 toSteps Sheet)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n A L b t : ℕ}
variable {S : Sheet p} {T : Point (ZMod p) → Prop} {r s k : ℕ}


def widthCost (L : ℕ) := L+L+(2+13*L)*(6*L)+(6*L)^2

theorem scale_width (hb : 3 ≤ b) (ht : 2 ≤ t) (L : ℕ) :
    L*t^(2*b+2) + L*t^(3*b) + (2+13*(L*t^b))*(6*(L*t^(b+1))) +
      (6*(L*t^(b+1)))^2 ≤ widthCost L*(t^b)^3 := by
  have ht' : 0 < t := by omega
  have h₀ : 2+13*(L*t^b) ≤ (2+13*L)*t^b := by
    rw [add_mul,mul_assoc 13]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
  have h₁ : t^(2*b+2) ≤ t^(3*b) := Nat.pow_le_pow_right ht' (by omega)
  have h₂ : (2+13*(L*t^b))*(6*(L*t^(b+1))) ≤ (2+13*L)*(6*L)*t^(3*b) := by
    refine (Nat.mul_le_mul_right _ h₀).trans ?_
    rw [← mul_assoc 6 L,mul_mul_mul_comm (2+13*L) (t^b),← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht' (by omega))
  have h₃ : (6*(L*t^(b+1)))^2 ≤ (6*L)^2*t^(3*b) := by
    rw [← mul_assoc,mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht' (by omega))
  rw [widthCost,← pow_mul t b 3,mul_comm b 3,
    add_mul (L+L+(2+13*L)*(6*L)) ((6*L)^2),add_mul (L+L),add_mul L L]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) le_rfl) h₂) h₃

theorem Retained.cubic [NeZero p] {f : ZMod p → ℝ}
    {E : X p 3 → Prop} {ξ : X p 3 → ZMod p}
    (h : Retained A L t b f E ξ T S) (hb : 3 ≤ b) (ht : 2 ≤ t) :
    width S ≤ widthCost L*(t^b)^3 :=
  (width_bound h.2.2.2.2.1).trans (scale_width hb ht L)

#print axioms scale_width
#print axioms Retained.cubic

end Cyclic.Orders.Joint.Height
end
