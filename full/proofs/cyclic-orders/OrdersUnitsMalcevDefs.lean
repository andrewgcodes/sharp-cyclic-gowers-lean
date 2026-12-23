import OrdersMalcevDefs
import OrdersCoordRealize
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! Intrinsic tangent directions of the ordered one-parameter
subgroups. The ambient tangent space need not be the coordinate space. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped ContDiff Manifold
set_option autoImplicit false
variable {d : ℕ} {H E : Type} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace E H]

def tangent (P : Frame d H) (i : Fin d) : GroupLieAlgebra 𝓘(ℝ,E) H :=
  mfderiv 𝓘(ℝ) 𝓘(ℝ,E) (fun t : ℝ => P.axis i (Multiplicative.ofAdd t)) (0:ℝ)
    (show TangentSpace 𝓘(ℝ) (0:ℝ) from (1:ℝ))

#check @tangent
#print axioms tangent
end Cyclic.Orders.Nil.Malcev.Frame
end
