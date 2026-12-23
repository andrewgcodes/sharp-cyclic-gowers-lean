import OrdersModelCube
import OrdersTorusDefs
import SharpGowersTwistDefs

/-! Signed products on real affine cubes, with base and directions
independently sampled from the half-open fundamental cell. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false
variable {r a k : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
  {θ : Z r → ℂ} {F : Vertex a → Vec r → ℂ} {f : Vec r → ℂ}

def mix (a : ℕ) (F : Vertex a → Vec r → ℂ) : ℂ :=
  ∫ h : Fin a → Torus r, ∫ x, Gowers.cube F (fun j => Ext.rep (h j)) (Ext.rep x)
    ∂haar r ∂Toral.law (haar r) a

theorem mix_eq (a : ℕ) (F : Vertex a → Vec r → ℂ) :
    mix a F = ∫ h : Fin a → Torus r, ∫ x,
      ∏ w, Gowers.twist w.card (F w (affine (Ext.rep x) (fun j => Ext.rep (h j)) w))
        ∂haar r ∂Toral.law (haar r) a := rfl

#print axioms mix_eq

end Cyclic.Orders.Nil.Slice
end
