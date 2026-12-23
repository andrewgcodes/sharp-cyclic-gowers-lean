import OrdersSpreadPanel

/-! Numerical budget for one removal. The two original
errors are subtracted and one lower dimensional slice is added. -/
noncomputable section
namespace Cyclic.Orders.Joint.Spread
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}



def loss (C : ℕ) := C*8+8
def expense (C : ℕ) := 2+C*8^4+(loss C)^4

lemma price (C c J n : ℕ) :
    c*(J+J+C*(8*n)^4+(loss C*n)^4) ≤ c*expense C*(J+n^4) := by
  rw [mul_assoc c (expense C)]
  apply Nat.mul_le_mul_left
  have h : 2*J ≤ expense C*J := Nat.mul_le_mul_right _ (by unfold expense;omega)
  calc
    _ = 2*J + (C*8^4+(loss C)^4)*n^4 := by ring
    _ ≤ expense C*J + expense C*n^4 := Nat.add_le_add h
      (Nat.mul_le_mul_right _ (by unfold expense;omega))
    _ = _ := (mul_add _ _ _).symm

lemma shifted {A B : ℝ → Prop} {x y u v : ℝ}
    (hx : A (x-u)) (hy : A (y-v)) (h : B y) :
    combine (combine A (reverse A)) B (x-(u-v)) := by
  exact ⟨x-u + -(y-v),y,⟨x-u,-(y-v),hx,by simpa only [reverse,neg_neg] using hy,rfl⟩,
    h,by abel⟩

#print axioms price
#print axioms shifted
end Cyclic.Orders.Joint.Spread
end
