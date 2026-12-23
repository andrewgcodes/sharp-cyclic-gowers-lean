import OrdersApexSegments
import OrdersLowerLie

/-! A competitor may choose the arithmetic convention separately
for each period and signal. Only the uniform bound is fixed. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil
set_option autoImplicit false
variable {s : ℕ}

def EitherHeight {d : ℕ} (G : Model d) (M : ℕ) := G.Rationality M ∨ G.PresentationHeight M

theorem lie_dimension (hs : 2 ≤ s) : CurveLower Model.Rationality s :=
  curve_lower_of_family hs (fun h3 _ => Lower.segment_lower_lie s h3)

theorem least_lie_exponent (hs : 2 ≤ s) (h : ExactUpper s) :
    IsLeast {e : ℝ | CurveAttainable Model.Rationality s e} ((s-2 : ℕ):ℝ) :=
  (lie_dimension hs).least hs (fun G hG => (G.rationality_iff _).mpr hG.lie_height) h

theorem either_dimension (hs : 2 ≤ s) : CurveLower EitherHeight s := by
  intro δ hδ hu k M L η D hη hb
  obtain ⟨B,hB⟩ := Lower.presentation_bound (⌈D⌉₊+1) k M
  apply segment_dimension hs δ hδ hu k (max B M) L η D hη
  intro N _ f hf hn
  obtain ⟨d,hd,G,hstep,hG,ht⟩ := hb N f hf hn
  have hdim : d < ⌈D⌉₊+1 := Nat.lt_succ_of_le (Nat.cast_le.mp (hd.trans (Nat.le_ceil _)))
  refine ⟨d,hd,G,hstep,?_,ht⟩
  intro i j t
  rcases hG with hr|hp
  · exact (hB hdim G hstep hr i j t).trans (Nat.cast_le.mpr (le_max_left _ _))
  exact (hp i j t).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem least_curve_exponent (hs : 2 ≤ s) (h : ExactUpper s) :
    IsLeast {e : ℝ | CurveAttainable EitherHeight s e} ((s-2 : ℕ):ℝ) :=
  (either_dimension hs).least hs
    (fun G hG => .inl ((G.rationality_iff _).mpr hG.lie_height)) h

theorem curve_infimum (hs : 2 ≤ s) (h : ExactUpper s) :
    sInf {e : ℝ | CurveAttainable EitherHeight s e} = ((s-2 : ℕ):ℝ) :=
  (least_curve_exponent hs h).csInf_eq

#print axioms least_lie_exponent
#print axioms either_dimension
#print axioms least_curve_exponent
#print axioms curve_infimum
end Cyclic.Orders.Goal
end
