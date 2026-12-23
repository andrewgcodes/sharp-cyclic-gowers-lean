import OrdersModelCube
import OrdersDefs

/-! Cyclic cubes confined to the initial open quarter of a period. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {s M d : ℕ} [NeZero M]

def wGood (h : Fin s → ZMod M) (x : ZMod M) : Prop :=
  ∀ w : Vertex s, 4*(Coord.affine x h w).val < M

end Cyclic.Orders.Nil
end
