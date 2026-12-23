import OrdersPolarRescale

/-! The coarse integers inherit the literal visible
additive equations. Their differences are linear readings
of the rescaled ordinary lifts, with no extra character. -/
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


def coarseEdge (i : Fin 3) (x : ZMod p) :=
  step G.u G.v (commonSlope 3) i G.S.coarse x

lemma coarse_motion (i : Fin 3) (x : ZMod p) :
    G.S.C (rescale G G.S.X i x) = (-6:ℝ) • realZ (coarseEdge G i x) := by
  rw [rescale,map_smul,coarseEdge,step,step,map_sub,map_sub,
    G.bounded.coarse_linear,G.bounded.coarse_linear]

lemma coarse_linear (i : Fin 3) :
    Freiman (usedAt (G.D ∘ (toSteps p).symm) i) G.S.coarse := by
  have hf : Freiman (usedAt (G.D ∘ (toSteps p).symm) i) G.S.X :=
    from_sheet G.ordinary i none
  intro x y z w hx hy hz hw he
  have hh := congrArg G.S.C (hf x y z w hx hy hz hw he)
  rw [map_add,map_add,← G.bounded.coarse_linear,← G.bounded.coarse_linear,
    ← G.bounded.coarse_linear,← G.bounded.coarse_linear,← map_add,← map_add] at hh
  exact funext fun j => Int.cast_injective (α:=ℝ) (congrFun hh j)

lemma coarse_node (hh : G.T h) (j : Fin (copiesDiag 3)) (w : Word 3) (i : Fin 3) :
    G.S.coarse (pointOn G h j w i) =
      G.S.coarse (G.u i + G.v j) + ∑ k ∈ w, coarseEdge G i (h k) :=
  vertex_law (coarse_linear G i) (G.mask _ hh) j w

#print axioms coarse_motion
#print axioms coarse_linear
#print axioms coarse_node

end Cyclic.Orders.Joint.Polarize
end
