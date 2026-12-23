import OrdersLayersNearFourAdvance
import OrdersLayersNearFourSweep

/-! Positive nonlinear selection in the two dimensions needed by
fourth-order diagonal descent. A sampled list has exactly one frame
per axis and its signed pairing has a uniform dyadic lower bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

theorem near_glue (b : ℕ) (hb : 1 ≤ b) (D : Geometry)
    (hm : MonotoneGeometry D) (hs : AxisInput b D) : Glued b D :=
  Sweep.glued (b := b) (D := D) hm (Sweep.advance (D := D) hb hm hs)

theorem glue_of_descriptors (b : ℕ) (hb : 1 ≤ b) (D : Geometry)
    (hm : MonotoneGeometry D) (h1 : DescriptorOne b D) (h2 : DescriptorTwo b D) :
    Glued b D := near_glue b hb D hm (axis_input (D := D) hb hm h1 h2)

#print axioms near_glue
#print axioms glue_of_descriptors
end Cyclic.Orders.NearFour
end
