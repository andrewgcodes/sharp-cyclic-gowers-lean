import OrdersGowersVariableForward
import OrdersGowersVariableTerminal
import OrdersCoordVariable
import OrdersDenomMetric
import OrdersPartnersVariable

/-! First forward step of the variable family induction. Only exact
agreement at the lower degree enters the positive-weight case. -/
namespace Cyclic.Orders.Agreement
set_option autoImplicit false

theorem forward_one (k j a b : ℕ) (hj : 1 ≤ j) (hk : j+1 < k) (he : Exact (j-1) a b) :
    ForwardOne k j a b :=
  VariableStep.of_metric (metric_laws k j a b hj he) (metric_moments k j a b (by omega))
    (variable_assemble k j hj hk)

#print axioms forward_one
#print axioms terminal
end Cyclic.Orders.Agreement
