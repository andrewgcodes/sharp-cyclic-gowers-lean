import OrdersMomentsExactFourSkewStep
import OrdersCoefficientsExactFourInitial
import OrdersDropExactFour

/-! The relative quadratic skew correction. The original offsets,
the larger list and the newly chosen kernel all use one scale. -/
namespace Cyclic.Orders.NearFour.Exact

theorem skew_step (h : GraphCoordinates) : SkewStep :=
  skew_of_initial (initial_step h)

theorem symmetric_graph : SkewStep := skew_step graphCoordinates

#check skew_step
#check symmetric_graph
#print axioms saturation
#print axioms skew_step
#print axioms symmetric_graph

end Cyclic.Orders.NearFour.Exact
