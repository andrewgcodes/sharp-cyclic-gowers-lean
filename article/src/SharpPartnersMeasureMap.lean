import SharpPartnersMeasureDefs
import Mathlib.MeasureTheory.Group.Arithmetic

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

variable {G H : Type} [MeasurableSpace G] [MeasurableSpace H]

def map4 (f : G → H) : Four G → Four H := Prod.map f (Prod.map f (Prod.map f f))

@[fun_prop] lemma measurable_map4 {f : G → H} (hf : Measurable f) : Measurable (map4 f) :=
  hf.prodMap (hf.prodMap (hf.prodMap hf))

@[fun_prop] lemma measurable_omit1 : Measurable (omit1 (G := G)) := measurable_snd

@[fun_prop] lemma measurable_omit2 : Measurable (omit2 (G := G)) := by unfold omit2; fun_prop

@[fun_prop] lemma measurable_omit3 : Measurable (omit3 (G := G)) := by unfold omit3; fun_prop

@[fun_prop] lemma measurable_omit4 : Measurable (omit4 (G := G)) := by unfold omit4; fun_prop

lemma mapMarginal {μ : Measure G} [SFinite μ] {ν : Measure (Four G)}
    {f : G → H} (hf : Measurable f) {g : Four G → Three G} {k : Four H → Three H}
    (hg : Measurable g) (hk : Measurable k)
    (he : k ∘ map4 f = Prod.map f (Prod.map f f) ∘ g)
    (hd : ν.map g ≤ μ.prod (μ.prod μ)) :
    (ν.map (map4 f)).map k ≤ (μ.map f).prod ((μ.map f).prod (μ.map f)) := by
  have h₁ := hf.prodMap hf
  rw [Measure.map_map hk (measurable_map4 hf),he,← Measure.map_map (hf.prodMap h₁) hg,
    Measure.map_prod_map μ μ hf hf,Measure.map_prod_map μ (μ.prod μ) hf h₁]
  exact Measure.map_mono hd (hf.prodMap h₁)

variable [AddCommGroup G] [AddCommGroup H] {μ : Measure G} {ν : Measure (Four G)} {n : ℕ}

lemma Coupling.finite (h : Coupling μ ν n) : IsFiniteMeasure μ :=
  ⟨h.total.trans_lt ENNReal.one_lt_top⟩

/-- Push all four labels through the same measurable additive homomorphism.
No injectivity or open mapping hypothesis is needed. -/
theorem Coupling.map [MeasurableAdd₂ H] [MeasurableNeg H] [MeasurableSingletonClass H]
    (h : Coupling μ ν n) (f : G →+ H) (hf : Measurable f) :
    Coupling (μ.map f) (ν.map (map4 f)) n := by
  let _ : IsFiniteMeasure μ := h.finite
  refine ⟨?_,?_,?_,
    mapMarginal hf measurable_omit1 measurable_omit1 rfl h.marginal1,
    mapMarginal hf measurable_omit2 measurable_omit2 rfl h.marginal2,
    mapMarginal hf measurable_omit3 measurable_omit3 rfl h.marginal3,
    mapMarginal hf measurable_omit4 measurable_omit4 rfl h.marginal4⟩
  · rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ]
    exact h.total
  · rw [Measure.map_apply (measurable_map4 hf) MeasurableSet.univ,Set.preimage_univ]
    exact h.mass
  · have hm : Measurable (fun z : Four H => z.1-z.2.1-z.2.2.1+z.2.2.2) := by fun_prop
    apply (ae_map_iff (measurable_map4 hf).aemeasurable (p := fun z : Four H =>
      z.1-z.2.1-z.2.2.1+z.2.2.2 = 0) (hm (measurableSet_singleton 0))).mpr
    filter_upwards [h.support] with z hz
    simpa only [map4,Prod.map_fst,Prod.map_snd,map_add,map_sub,map_zero] using congrArg f hz

#print axioms Coupling.map

end Cyclic.Sharp.Euclid
end
