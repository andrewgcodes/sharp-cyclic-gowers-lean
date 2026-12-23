import SharpPartnersRestrictionGeneral
import SharpNetworkTransport

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

/-- Restriction to a kernel torus of codimension O(n) beyond the
initially prescribed frequencies, uniformly in the ambient dimensions. -/
theorem restriction : RestrictionStatement :=
  of_general Thick.general_popular

#print axioms restriction

end Cyclic.Sharp.Lifted
end
