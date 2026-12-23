import U3PartnersProof
import U3DenomFrequency

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false

/-- Section 4, in binary units. Starting with the integer coordinate
input, split digits, extract a structured piece of the large spectrum,
and choose a distribution at every point of the base group. -/
theorem of_stage (h : Denom.FrequencyStage) : Statement :=
  prediction (Denom.frequency_theorem h)

#print axioms of_stage

end Cyclic.U3.Predict
end
