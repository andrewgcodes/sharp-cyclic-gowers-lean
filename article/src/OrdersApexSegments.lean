import OrdersApexCurve
import OrdersLowerSegments

/-! The optimal real exponent also applies to unrestricted integer
polynomial segments of any bounded step and presentation height. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil
set_option autoImplicit false
variable {s : ℕ}

theorem segment_dimension (hs : 2 ≤ s) : CurveLower Model.PresentationHeight s :=
  curve_lower_of_family hs (fun h3 _ => Lower.segment_lower s h3)

theorem least_segment_exponent (hs : 2 ≤ s) (h : ExactUpper s) :
    IsLeast {e : ℝ | CurveAttainable Model.PresentationHeight s e} ((s-2 : ℕ):ℝ) :=
  (segment_dimension hs).least hs
    (fun G hG => (G.presentation_iff _).mpr (by simpa using hG.group_height)) h

theorem segment_infimum (hs : 2 ≤ s) (h : ExactUpper s) :
    sInf {e : ℝ | CurveAttainable Model.PresentationHeight s e} = ((s-2 : ℕ):ℝ) :=
  (least_segment_exponent hs h).csInf_eq

#print axioms segment_dimension
#print axioms least_segment_exponent
#print axioms segment_infimum
end Cyclic.Orders.Goal
end
