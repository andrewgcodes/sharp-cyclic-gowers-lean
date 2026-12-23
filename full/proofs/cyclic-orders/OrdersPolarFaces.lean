import OrdersPolarDependence

/-! The diagonal phase uses the sign from the
conjugated base cube. Its third difference is the negative
of the forward third difference. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}


def alternating (g : Word 3 → ℝ) := ∑ w, (-1:ℝ)^w.card*g w

def third (g : Word 3 → ℝ) :=
  g {0,1,2} - g {0,1} - g {0,2} - g {1,2} + g {0} + g {1} + g {2} - g ∅

set_option maxHeartbeats 1300000 in
lemma alternating_eq (g : Word 3 → ℝ) : alternating g = -third g := by
  have he : (univ : Finset (Word 3)) = {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide
  rw [alternating,he,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton]
  rw [show ({0,2} : Word 3).card = 2 by decide,
    show ({1,2} : Word 3).card = 2 by decide,
    show ({0,1,2} : Word 3).card = 3 by decide]
  norm_num [third]
  ring

lemma third_rect (g : Word 3 → ℝ) :
    third g = rect g {0} 1 2 - rect g ∅ 1 2 := by
  rw [third,rect,rect,
    show (insert 1 (insert 2 ({0}:Word 3))) = {0,1,2} by decide,
    show (insert 1 ({0}:Word 3)) = {0,1} by decide,
    show (insert 2 ({0}:Word 3)) = {0,2} by decide]
  change _ = (g {0,1,2} - g {0,1} - g {0,2} + g {0}) -
    (g {1,2} - g {1} - g {2} + g ∅)
  ring

lemma alternating_zero (g : Word 3 → ℝ)
    (h : rect g {0} 1 2 = rect g ∅ 1 2) : alternating g = 0 := by
  rw [alternating_eq,third_rect,h,sub_self,neg_zero]

#print axioms alternating_eq
#print axioms third_rect
#print axioms alternating_zero

end Cyclic.Orders.Joint.Polarize
end
