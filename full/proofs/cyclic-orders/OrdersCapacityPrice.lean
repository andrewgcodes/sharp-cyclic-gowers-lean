import OrdersCapacityRatio

/-! Power accounting for the signed-to-padding ratio.
The width includes the sum over the three roles. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ}

lemma column_bound {A n H l : ℕ} (ha : 2 ≤ A)
    (hr : r ≤ A) (hn : n ≤ A) (hh : H ≤ A) (hl : l ≤ A) :
    columnCost r n H l ≤ 10*A^2 := by
  have h₀ : H+2 ≤ 2*A := by omega
  have h₁ : n+H+1+2 ≤ 4*A := by omega
  have h₂ : H+l+2 ≤ 3*A := by omega
  unfold columnCost
  nlinarith only [h₀,Nat.mul_le_mul h₁ hr,Nat.mul_le_mul h₂ hr,Nat.le_self_pow
    (by decide : 2 ≠ 0) A]

lemma tuple_bound {A n H l R w b : ℕ} (ha : 2 ≤ A) (hr : r ≤ A) (hn : n ≤ A)
    (hh : H ≤ A) (hl : l ≤ A) (hR : R ≤ A*w+A^2) (hw : w ≤ A*b) :
    (R+columnCost r n H l)*w ≤ (11+b)*A^2*(A*b) := by
  apply Nat.mul_le_mul _ hw
  have hc := column_bound ha hr hn hh hl
  nlinarith only [hc,hR,Nat.mul_le_mul_left A hw]

end Cyclic.Orders.Joint.Capacity
end
