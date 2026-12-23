import OrdersNearFourDefs

/-! Exact local compatibility between a character displacement
modulo integers and the already selected real lifts. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

def Realizes (Y : ZMod p → Vec r) (h : ZMod p) (v : Vec r) : Prop :=
  ∀ i, ∃ m : ℤ, Y h i - v i = m

def StableGrid [NeZero p] (n : ℕ) (Y : ZMod p → Vec r) : Prop :=
  ∃ E : Finset (ZMod p), eps n ≤ Cube.pr (· ∈ E) ∧
    ∀ x ∈ E, ∀ y ∈ E, ∀ v, Realizes Y (x-y) v → ‖v‖ ≤ eps n → Y x - Y y = v

end Cyclic.Orders.NearFour
end
