import OrdersLowerNearFourFiniteBatch
import OrdersLowerNearFourFiniteCore
import OrdersFibreNearFourEnergy

/-! Finite shared observations given the noise theorem. All remaining
steps are discharged here, including the two-label conditioning cost,
the prefix argument, amplification, and exact Fourier separation. -/
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

theorem finite_shared (h : Kernel.Noise) : FiniteShared :=
  Observation.assemble (Observation.sampled h) amplify

#print axioms finite_shared
end Cyclic.Orders.NearFour
