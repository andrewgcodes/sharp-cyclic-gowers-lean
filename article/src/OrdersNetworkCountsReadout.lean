import OrdersNetworkCountsCurve
import OrdersCoordNormalize
import OrdersGowersBalanceCompact
import OrdersNetworkHaar

/-! Uniform tests for curves before centering, and the readout
on the cube group realizing the Haar cube moment. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k p arity : ℕ} {G : Model d}

namespace Lines

def translates (F : G.Readout) : C(Vec d × G.Space,ℂ) where
  toFun z := F (G.leftAction z.1 z.2)
  continuous_toFun := by
    have hc : Continuous G.ofVec := continuous_id
    exact F.continuous.comp ((hc.comp continuous_fst).smul continuous_snd)

lemma integral_preserved {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {F : Y → ℂ} (hF : Measurable F) :
    (∫ x, F (f x) ∂μ) = ∫ y, F y ∂ν :=
  (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

theorem before_center (h : Distributed G) (F : G.Readout) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : ℤ → Vec d, G.Curve g →
      (∀ x y : ℤ, (x:ZMod p) = (y:ZMod p) → G.EquivMod (g x) (g y)) → Avoid T g →
      ‖(𝔼 n : ZMod p, F (G.project (g n.val))) - ∫ y, F y ∂G.haar‖ ≤ ε := by
  let K := (translates F).curry '' Set.Icc (0:Vec d) 1
  have hK : IsCompact K := isCompact_Icc.image (translates F).curry.continuous
  obtain ⟨T,P,H⟩ := distributed_compact h hK hε
  refine ⟨T,P,?_⟩
  intro p _ hp hP g hg hper hav
  obtain ⟨x,hx,c,hc,hl⟩ := normalize hg hper
  have ha : Avoid T c.path := by
    intro L hL
    rw [Test.hit,test_eq L hl]
    exact hav L hL
  have ht := H p hp hP c ha _ (Set.mem_image_of_mem (translates F).curry hx)
  change ‖(𝔼 n : ZMod p, F (G.leftAction x (G.project (c.path n.val)))) -
      ∫ y, F (G.leftAction x y) ∂G.haar‖ ≤ ε at ht
  simp only [Model.leftAction_project,hc,integral_preserved (G.haar_invariant x)
    F.continuous.measurable] at ht
  exact ht

def productReadout (arity : ℕ) (F : G.Readout) : C((Vertex arity → G.Space),ℂ) where
  toFun z := ∏ w, Gowers.twist w.card (F (z w))
  continuous_toFun := by
    apply continuous_finsetProd
    intro w _
    have hf := F.continuous.comp (continuous_apply w (A := fun _ : Vertex arity => G.Space))
    by_cases h : w.card % 2 = 0
    · simpa only [Gowers.twist,if_pos h] using! hf
    · simpa only [Gowers.twist,if_neg h] using! hf.star

def cubeReadout (arity : ℕ) (F : G.Readout) : (cubeModel G arity).Readout :=
  (productReadout arity F).comp ⟨G.cubeMap arity,G.continuous_cubeMap arity⟩

lemma cube_integral (arity : ℕ) (F : G.Readout) :
    (∫ y, cubeReadout arity F y ∂(cubeModel G arity).haar) = G.meanCube arity F :=
  integral_preserved (G.cubeMap_preserving arity) (productReadout arity F).continuous.measurable

lemma cube_read (F : G.Readout) (g : Cycle G p) (a v : Param arity ℤ) (n : ℤ) :
    cubeReadout arity F ((cubeModel G arity).project (raw g a v n)) =
      ∏ w : Vertex arity, Gowers.twist w.card (F (G.project (g.path (atWord (line a v n) w)))) := by
  change (∏ w : Vertex arity, Gowers.twist w.card
    (F (G.project (decode G arity (raw g a v n) w)))) = _
  simp only [decode_raw]

#print axioms before_center
#print axioms cube_integral
#print axioms cube_read
end Lines
end Cyclic.Orders.Nil.Balance
end
