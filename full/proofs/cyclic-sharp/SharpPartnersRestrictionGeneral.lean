import SharpPartnersRestrictionTransfer
import SharpGowersSectionRestrict

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

theorem transfer : Transfer := by
  intro d m r s n M A P Q B h e he he' hB hfin hu hfib hl
  rw [← simplify_cost]
  have hp : 0 < eps n := by unfold eps; positivity
  exact h.restrict e he he' (by positivity) hp (pow_pos hp _) hB hfin hu (ae_of_all _ hfib) hl

theorem of_general (hg : Thick.GeneralStatement) : RestrictionStatement :=
  of_transfer hg transfer

#print axioms transfer
#print axioms of_general

end Cyclic.Sharp.Lifted
end
