import OrdersCoordPower
import OrdersNetworkNested
import SharpDenomPrimitive
import OrdersGowersSplit

/-!
# A primitive cut from selected partial Fourier mass

Take the full integer kernel of the selected rows. The resulting
primitive map can be composed with any previous torus action, including
one with nontrivial kernel. Only the rank of the newly selected rows
is charged in this step.
-/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory UnitAddTorus Finset
open scoped BigOperators
set_option autoImplicit false
variable {j n t u v : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]

namespace Cut

lemma primitive_for (W : Finset (Z t)) :
    ∃ (u : ℕ) (K : Primitive t u), t-u ≤ rank W ∧
      ∀ k ∈ W, ∀ z, mFourier k (K.torus z) = 1 := by
  let A := Split.choose (Split.freq W)
  refine ⟨_,Primitive.ofSplit A,?_,?_⟩
  · rw [Split.freq_rank]
    omega
  rw [Primitive.ofSplit_torus]
  exact fun _ hk z => A.kills hk z

omit [MeasurableSpace X] in
lemma unchanged (i : Torus t →+ X) : i.comp (Primitive.id t).torus = i :=
  AddMonoidHom.ext fun x => congrArg i (Ext.torus_rep x)

omit [MeasurableSpace X] in
lemma twice (i : Torus t →+ X) (K : Primitive t u) (J : Primitive u v) :
    i.comp (K.comp J).torus = (i.comp K.torus).comp J.torus :=
  AddMonoidHom.ext fun x => congrArg i (K.comp_torus J x)

lemma anti {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m]
    (i : Torus t →+ X) (hi : Measurable i) {F : Args j X → X → ℂ}

include hi in
lemma energy_int (hF : Measurable (Function.uncurry F)) (hb : ∀ a x, ‖F a x‖ ≤ 1) :
    Integrable (fun a => energy m i (F a)) (law m j) := by
  apply Integrable.of_bound (measurable_energy m i hi hF).aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun a => ?_
  rw [Real.norm_of_nonneg (energy_nonneg m i _)]
  exact energy_bound m i (hb a)

variable [m.IsAddLeftInvariant]

include hi in
theorem project_rows (hF : Family F) (W : Finset (Z t)) :
    ∃ (u : ℕ) (K : Primitive t u), t-u ≤ rank W ∧
      (∫ a, ∑ k ∈ W, power m i (F a) k ∂law m j) ≤ score m (i.comp K.torus) F := by
  obtain ⟨s,K,hd,hk⟩ := primitive_for W
  refine ⟨s,K,hd,integral_mono_of_nonneg (Filter.Eventually.of_forall fun a =>
      sum_nonneg fun k _ => power_nonneg m i (F a) k)
    (energy_int m (i.comp K.torus) (hi.comp K.torus_measurable) hF.meas hF.unit)
    (Filter.Eventually.of_forall fun a => ?_)⟩
  have hm : Measurable (F a) := hF.meas.comp (measurable_const.prodMk measurable_id)
  exact nested m i hi K.torus K.torus_measurable hm (hF.unit a) W hk

end Cut

theorem pick_cut (hp : Pick j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ F : Args j X → X → ℂ, Family F →
        eps n ≤ squares m i F →
        ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^C ∧ eps (C*n) ≤ score m (i.comp K.torus) F := by
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi F hF hsq
  obtain ⟨W,hW,hm⟩ := h hn m hs i hi F hF hsq
  obtain ⟨s,K,hd,he⟩ := Cut.project_rows m i hi hF W
  exact ⟨s,K,hd.trans hW,hm.trans he⟩

#print axioms Cut.project_rows
#print axioms pick_cut
end Cyclic.Orders.Toral
