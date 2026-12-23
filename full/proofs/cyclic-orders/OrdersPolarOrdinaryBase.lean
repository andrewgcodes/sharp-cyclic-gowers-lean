import OrdersPolarPlain

/-! The visible slot and each ordered pair of
companions on the actual triple have the orientations
required by the common trilinear formula. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)


def extendsAll := ∀ i j, Extends (family G i j).2 Z

omit [Fact (Nat.Prime p)] [Tall.Scale] in
lemma node_entry (i : Fin 3) (z : X p 3) :
    entry i ((toSteps p).symm z) = z i := by fin_cases i <;> rfl

theorem plain_product (i : Fin 3) (a : ℝ) (M : Vec G.S.d →ₗ[ℝ] ℝ)
    (Q : BiAffine l s) {U : ZMod p → Vec l} {V : ZMod p → Vec s}
    (hu : Freiman (usedAt (G.D ∘ (toSteps p).symm) (left i)) U)
    (hv : Freiman (usedAt (G.D ∘ (toSteps p).symm) (right i)) V)
    (hz : extendsAll G Z) (eu : Extends (rescale G U (left i)) Z)
    (ev : Extends (rescale G V (right i)) Z) :
    (fun x => (a + M (G.S.X (entry i x))) * Q.eval (U (companion i x).1)
      (V (companion i x).2)) ∈ plain G Z := by
  have hx : Freiman (usedAt (G.D ∘ (toSteps p).symm) i) G.S.X := from_sheet G.ordinary i none
  obtain ⟨T,hT⟩ := ordinary_product G i (left i) (right i) a M Q hx hu hv
    (hz i 0) eu ev
  refine ⟨T,fun h hh => ?_⟩
  change (∑ j, alternating (fun w =>
    (a + M (G.S.X (entry i ((toSteps p).symm (pointOn G h j w))))) *
    Q.eval (U (companion i ((toSteps p).symm (pointOn G h j w))).1)
      (V (companion i ((toSteps p).symm (pointOn G h j w))).2))) = _
  simp only [node_entry,node_pair]
  exact hT h hh

#print axioms node_entry
#print axioms plain_product

end Cyclic.Orders.Joint.Polarize
end
