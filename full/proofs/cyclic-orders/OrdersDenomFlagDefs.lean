import OrdersNearFourDefs
import GowersDiagonal

/-! The real linear phase after the common-slope diagonal operation.
The outer conjugation cancels the order in the forward-difference sign. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour (Vec)
open scoped Classical
set_option autoImplicit false

def phase {p r m : ℕ} (V : (Fin r → ZMod p) → Vec m →ₗ[ℝ] ℝ)
    (a : Fin r → ZMod p) (b : Fin (Gowers.copiesDiag r) → ZMod p)
    (c : ZMod p) (h : Fin r → ZMod p) : Vec m →ₗ[ℝ] ℝ :=
  ∑ j, ∑ w : Word r, ((-1:ℝ)^w.card) •
    V (fun i => a i + Gowers.vertex (fun l => c*h l) (b j) w)

#print axioms phase
end Cyclic.Orders.Flag
end
