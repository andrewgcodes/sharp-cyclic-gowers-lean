import OrdersRectNearFourDescriptorCore
import OrdersUnitsNearFour
import OrdersLayersNearFourGate

/-! Compiled frequency descriptors on the realized geometry. -/
noncomputable section
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

theorem descriptor_one (b : ℕ) (hb : 1 ≤ b) (h : Gate.MatchingTheorem) :
    DescriptorOne b (D b) :=
  Descriptor.one_of_capture b hb graph_lifts Gate.compile_one
    (fun A ha => Gate.capture_of_matching b A hb ha h)

theorem descriptor_two (b : ℕ) (hb : 1 ≤ b) (h : Gate.MatchingTheorem) (hp : Pairs b) :
    DescriptorTwo b (D b) :=
  Descriptor.two_of_capture b hb hp Gate.compile
    (fun A ha => Gate.capture_of_matching b A hb ha h)

theorem descriptors (b : ℕ) (hb : 1 ≤ b) (hp : Pairs b) :
    DescriptorOne b (D b) ∧ DescriptorTwo b (D b) :=
  ⟨Descriptor.one_of_capture b hb graph_lifts Gate.compile_one
     (fun A ha => Gate.axis_capture b A hb ha),
   Descriptor.two_of_capture b hb hp Gate.compile
     (fun A ha => Gate.axis_capture b A hb ha)⟩

#print axioms descriptors
#print axioms descriptor_one
#print axioms descriptor_two
end Cyclic.Orders.NearFour
end
