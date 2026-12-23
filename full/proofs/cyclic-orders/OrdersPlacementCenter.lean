import OrdersPlacementStability
import OrdersUnitsNearFourAffine

/-! Center the auxiliary clock for the integer row. Its
size and the size of the last integer correction are both
independent of every unrounded row coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Placement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
variable {m n : ℕ} {R x y : Vec m} {c s t δ : ℝ}
open NearFour (AffineLift)
variable {H : Type} [AddCommGroup H] {u : H → Vec m}


def clock (R x : Vec m) := roundedRow R x - (round (roundedRow R x) : ℝ)

def adjust (R x : Vec m) (c : ℝ) : ℤ := ⌊cut R x c (clock R x)⌋

lemma clock_lift (R x : Vec m) : Lift R x (clock R x) := by
  exact ⟨round (roundedRow R x),sub_sub_cancel _ _⟩

lemma clock_bound (R x : Vec m) : |clock R x| ≤ 1/2 := abs_sub_round _

theorem adjust_bound (R : Vec m) (hx : ∀ i, |x i| ≤ 1) (hc : |c| ≤ 1) :
    |(adjust R x c : ℝ)| ≤ (m:ℝ)/2+3 := by
  have h := residual_bound R hx
  have hs := clock_bound R x
  have ht : |cut R x c (clock R x)| ≤ (m:ℝ)/2+2 := by
    unfold cut
    refine (abs_add_le _ _).trans ?_
    have ha := abs_add_le (residual R x) (clock R x)
    linarith only [h,hs,hc,ha]
  unfold adjust
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have hl := Int.floor_le (cut R x c (clock R x))
  have hu := Int.lt_floor_add_one (cut R x c (clock R x))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem grid_address (R x : Vec m) (c : ℝ) :
    (⌊row R x + c⌋ : ℝ) = roundedRow R x - clock R x + (adjust R x c : ℝ) :=
  (clock_lift R x).address c

#print axioms clock_lift
#print axioms clock_bound
#print axioms adjust_bound
#print axioms grid_address

end Cyclic.Orders.Joint.Placement
end
