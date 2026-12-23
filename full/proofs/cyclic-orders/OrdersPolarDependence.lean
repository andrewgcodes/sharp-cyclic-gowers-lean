import OrdersPolarCoarse

/-! If the three coarse blocks agree then every
external integer is identical on the two masked cubes.
This holds before taking a field residue. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) {h h' : X p 3}
open NearFour.Anchor (realZ)
open Response.Refine (tags)
open Response (Sheet)


def coarseKey (h : X p 3) := fun k i => coarseEdge G i (h k)

lemma match_coarse (hh : G.T h) (hh' : G.T h') (he : coarseKey G h = coarseKey G h')
    (j : Fin (copiesDiag 3)) (w : Word 3) (i : Fin 3) :
    G.S.coarse (pointOn G h j w i) = G.S.coarse (pointOn G h' j w i) := by
  rw [coarse_node G hh,coarse_node G hh']
  exact congrArg (_ + ·) (sum_congr rfl fun k _ => congrFun (congrFun he k) i)

lemma match_entry (hh : G.T h) (hh' : G.T h') (he : coarseKey G h = coarseKey G h')
    (j : Fin (copiesDiag 3)) (w : Word 3) :
    G.S.word ((toSteps p).symm (pointOn G h j w)) =
      G.S.word ((toSteps p).symm (pointOn G h' j w)) := by
  apply congrArg G.S.z
  exact Prod.ext (match_coarse G hh hh' he j w 0)
    (Prod.ext (match_coarse G hh hh' he j w 1) (match_coarse G hh hh' he j w 2))

theorem match_outer (hh : G.T h) (hh' : G.T h') (he : coarseKey G h = coarseKey G h') :
    outerWord G.S G.u G.v (commonSlope 3) h = outerWord G.S G.u G.v (commonSlope 3) h' := by
  funext i
  unfold outerWord wordAt signedSum
  exact sum_congr rfl fun j _ => sum_congr rfl fun w _ =>
    congrArg ((-1:ℤ)^w.card * ·) (congrFun (match_entry G hh hh' he j w) i)

#print axioms match_entry
#print axioms match_outer

end Cyclic.Orders.Joint.Polarize
end
