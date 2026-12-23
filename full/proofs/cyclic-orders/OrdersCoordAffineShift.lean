import OrdersCoordAffineAlgebra

/-! At each layer compare the joint sample law with independent Haar.
A pair of arbitrary translations lifts through the two distinct times
by solving the real linear equations before reduction modulo one. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model.Sample
open MeasureTheory Filter
open Cyclic.Sharp (Torus)
open scoped Classical
set_option autoImplicit false
variable {d k n m : ℕ} (G : Model d)

def act (u v : Vec d) (q : Points G) : Points G :=
  (G.leftAction u q.1,G.leftAction v q.2)

def affineTest (n m : ℕ) (x y : G.Space) (p : Domain d) : Points G :=
  act G (pos n p) (pos m p) (x,y)

lemma act_meas (u v : Vec d) : Measurable (act G u v) :=
  ((G.continuous_leftAction u).measurable.comp measurable_fst).prodMk
    ((G.continuous_leftAction v).measurable.comp measurable_snd)

lemma pos_meas (n : ℕ) : Measurable (pos (d := d) n) :=
  ((Sharp.Ext.measurable_rep d).comp measurable_fst).add
    (((Sharp.Ext.measurable_rep d).comp measurable_snd).const_smul (n:ℝ))

lemma affineTest_meas (n m : ℕ) (x y : G.Space) : Measurable (affineTest G n m x y) :=
  (G.continuous_action.measurable.comp (f := fun p => (pos n p,x))
    ((pos_meas n).prodMk measurable_const)).prodMk
  (G.continuous_action.measurable.comp (f := fun p => (pos m p,y))
    ((pos_meas m).prodMk measurable_const))

def law (n m : ℕ) (x y : G.Space) := (uniform d).map (affineTest G n m x y)

instance law_prob (n m : ℕ) (x y : G.Space) : IsProbabilityMeasure (law G n m x y) :=
  Measure.isProbabilityMeasure_map (affineTest_meas G n m x y).aemeasurable

lemma move_preserving (a b : Vec d) : MeasurePreserving (move a b) (uniform d) (uniform d) :=
  (measurePreserving_add_right (Sharp.haar d) (Sharp.Ext.torus a)).prod
    (measurePreserving_add_right (Sharp.haar d) (Sharp.Ext.torus b))

lemma integral_preserving {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}
    {φ : X → Y} {F : Y → E} (h : MeasurePreserving φ μ ν) (hf : StronglyMeasurable F) :
    (∫ x, F (φ x) ∂μ) = ∫ y, F y ∂ν :=
  (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

def InvariantLayers (μ : Measure (Points G)) : Prop :=
  ∀ (k : ℕ) (F : Points G → ℝ), Measurable F → Ignores G (k+1) F →
    ∀ u v, G.level k u → G.level k v →
      (∫ q, F (act G u v q) ∂μ) = ∫ q, F q ∂μ

theorem product_invariant : InvariantLayers G (G.haar.prod G.haar) := by
  intro k F hF _ u v _ _
  exact integral_preserving (φ := act G u v)
    ((G.haar_invariant u).prod (G.haar_invariant v)) hF.stronglyMeasurable

theorem sample_invariant (hne : n ≠ m) (x y : G.Space) :
    InvariantLayers G (law G n m x y) := by
  intro k F hF h u v hu hv
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := solve G hne hu hv
  have htrans (p : Domain d) :
      F (act G u v (affineTest G n m x y p)) = F (affineTest G n m x y (move a b p)) := by
    obtain ⟨x,rfl⟩ := G.project_surjective x
    obtain ⟨y,rfl⟩ := G.project_surjective y
    have hX := pair_move G ha hb p x n
    have hY := pair_move G ha hb p y m
    rw [h₁] at hX
    rw [h₂] at hY
    simp only [affineTest,act,leftAction_project]
    exact (test_eq G h hX hY).symm
  have hm := affineTest_meas G n m x y
  unfold law
  rw [integral_map (f := fun q => F (act G u v q)) hm.aemeasurable (hF.comp (act_meas G u v)).aestronglyMeasurable,
    integral_map hm.aemeasurable hF.aestronglyMeasurable]
  simp only [htrans]
  exact integral_preserving (move_preserving a b) (hF.comp hm).stronglyMeasurable

#print axioms product_invariant
#print axioms sample_invariant
end Cyclic.Orders.Nil.Model.Sample
