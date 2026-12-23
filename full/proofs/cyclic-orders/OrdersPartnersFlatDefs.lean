import OrdersNetworkFlat
import OrdersDenomFlat

noncomputable section
namespace Cyclic.Orders.Nil.Flat
open Finset MeasureTheory Filter Topology
open Sharp (Torus haar rationalMass)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d r s M : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
variable (A : Frame G N r) (F : G.Readout) (p : Vec d × Vec d) (q : Vertex s → G.Space)

def test (w : Vertex s) (x : Torus r × ZMod M) : ℂ :=
  if 4*x.2.val < M then F (A.action.act x.1
    (G.leftAction (p.1 + (x.2.val:ℝ) • p.2) (q w))) else 0

lemma test_continuous_at (w : Vertex s) (n : ZMod M) :
    Continuous (fun z => test A F p q w (z,n)) :=
  by
    by_cases hn : 4*n.val < M
    · simp only [test,if_pos hn]
      exact F.continuous.comp (A.action.continuous_act continuous_id continuous_const)
    simp only [test,if_neg hn]
    exact continuous_const

lemma test_continuous [TopologicalSpace (ZMod M)] [DiscreteTopology (ZMod M)] (w : Vertex s) :
    Continuous (test (M := M) A F p q w) :=
  continuous_prod_of_discrete_right.mpr (test_continuous_at A F p q w)

lemma test_measurable [NeZero M] (w : Vertex s) : Measurable (test (M := M) A F p q w) := by
  have hb : Measurable (fun n : ZMod M => G.leftAction (p.1 + (n.val:ℝ) • p.2) (q w)) :=
    measurable_of_countable _
  have hc : MeasurableSet {x : Torus r × ZMod M | 4*x.2.val < M} :=
    (measurable_snd (α := Torus r)) (t := {n : ZMod M | 4*n.val < M})
      (Set.to_countable _).measurableSet
  have hact : Measurable (fun x : Torus r × ZMod M =>
      A.action.act x.1 (G.leftAction (p.1 + (x.2.val:ℝ) • p.2) (q w))) :=
    A.action.cont.measurable.comp (f := fun x : Torus r × ZMod M =>
      (x.1,G.leftAction (p.1 + (x.2.val:ℝ) • p.2) (q w)))
      (measurable_fst.prodMk (hb.comp measurable_snd))
  exact Measurable.ite hc (F.continuous.measurable.comp hact) measurable_const

lemma test_bound (hf : ∀ x, ‖F x‖ ≤ 1) (w : Vertex s) (x : Torus r × ZMod M) :
    ‖test A F p q w x‖ ≤ 1 := by
  unfold test
  split
  · exact hf _
  simp

#print axioms test_measurable
#print axioms test_bound

end Cyclic.Orders.Nil.Flat
end
