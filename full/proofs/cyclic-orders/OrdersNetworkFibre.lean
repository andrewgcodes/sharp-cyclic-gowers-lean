import OrdersNetworkHaar

/-! A continuous lattice homomorphism determines a map of compact
quotients. An injective such map pushes Haar to the unique law on its
image invariant under left translations by the subgroup. -/

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d e k a : ℕ} {G : Model d} {J : Model e} {K : Model k}

namespace Model

@[simp] lemma action_zero (G : Model d) (x : G.Space) : G.leftAction 0 x = x :=
  one_smul G.Point x

lemma action_mul (G : Model d) (x y : Vec d) (z : G.Space) :
    G.leftAction (G.mul x y) z = G.leftAction x (G.leftAction y z) :=
  mul_smul (G.ofVec x) (G.ofVec y) z

lemma action_measurable (G : Model d) : Measurable (Function.uncurry G.leftAction) :=
  G.continuous_action.measurable

theorem image_unique {X : Type} [MeasurableSpace X] {f : G.Space → X}
    (hf : MeasurableEmbedding f) (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.range f)
    (h : ∀ u, ∃ T : X → X, MeasurePreserving T μ μ ∧ f ∘ G.leftAction u = T ∘ f) :
    μ = G.haar.map f := by
  let ν := μ.map hf.invFun
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.measurable_invFun.aemeasurable
  have he : ν.map f = μ := by
    rw [show ν = μ.map hf.invFun from rfl,Measure.map_map hf.measurable hf.measurable_invFun]
    have hcomp : f ∘ hf.invFun =ᵐ[μ] id := by
      filter_upwards [hs] with x hx
      obtain ⟨p,rfl⟩ := hx
      exact congrArg f (hf.leftInverse_invFun p)
    rw [Measure.map_congr hcomp,Measure.map_id]
  have hv : ν = G.haar := by
    apply G.haar_unique
    intro u
    have hm := (G.continuous_leftAction u).measurable
    obtain ⟨T,ht,hc⟩ := h u
    refine ⟨hm,hf.map_injective ?_⟩
    rw [Measure.map_map hf.measurable hm,hc,← Measure.map_map ht.measurable hf.measurable,he,
      ht.map_eq]
  rw [← he,hv]

namespace Hom
variable (f : K.Hom G)

def onSpace : K.Space → G.Space :=
  Quotient.lift (fun x : K.Point => G.project (f.toFun x))
    (fun _ _ h => G.project_eq.mpr (f.equiv (QuotientGroup.leftRel_apply.mp h)))

@[simp] lemma onSpace_project (x : Vec k) : f.onSpace (K.project x) = G.project (f.toFun x) := rfl

lemma onSpace_continuous (hc : Continuous f.toFun) : Continuous f.onSpace :=
  (QuotientGroup.isQuotientMap_mk K.lattice).continuous_iff.mpr (G.project_continuous.comp hc)

lemma onSpace_action (u : Vec k) (x : K.Space) :
    f.onSpace (K.leftAction u x) = G.leftAction (f.toFun u) (f.onSpace x) := by
  obtain ⟨x,rfl⟩ := K.project_surjective x
  rw [leftAction_project,onSpace_project,onSpace_project,leftAction_project,f.mul]

lemma onSpace_injective (h : ∀ x y, G.EquivMod (f.toFun x) (f.toFun y) → K.EquivMod x y) :
    Function.Injective f.onSpace := by
  intro x y he
  obtain ⟨x,rfl⟩ := K.project_surjective x
  obtain ⟨y,rfl⟩ := K.project_surjective y
  exact K.project_eq.mpr (h x y (G.project_eq.mp he))

theorem onSpace_preserving (hc : Continuous f.toFun) (ho : Function.Surjective f.toFun) :
    MeasurePreserving f.onSpace K.haar G.haar := by
  have hm := (f.onSpace_continuous hc).measurable
  let _ : IsProbabilityMeasure (K.haar.map f.onSpace) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm,G.haar_unique _ ?_⟩
  intro u
  obtain ⟨v,rfl⟩ := ho u
  have ht := (G.continuous_leftAction (f.toFun v)).measurable
  have he : G.leftAction (f.toFun v) ∘ f.onSpace = f.onSpace ∘ K.leftAction v :=
    (funext (f.onSpace_action v)).symm
  refine ⟨ht,?_⟩
  rw [Measure.map_map ht hm,he,← Measure.map_map hm (K.haar_invariant v).measurable,
    (K.haar_invariant v).map_eq]

def orbitLaw := K.haar.map f.onSpace

lemma orbit_preserving (hc : Continuous f.toFun) :
    MeasurePreserving f.onSpace K.haar f.orbitLaw :=
  ⟨(f.onSpace_continuous hc).measurable,rfl⟩

theorem orbit_invariant (hc : Continuous f.toFun) (hi : Function.Injective f.onSpace)
    (u : Vec d) (hu : ∀ x, G.leftAction u (f.onSpace x) ∈ Set.range f.onSpace)
    (hn : ∀ y, ∃ z, G.mul (f.toFun y) u = G.mul u (f.toFun z)) :
    MeasurePreserving (G.leftAction u) f.orbitLaw f.orbitLaw := by
  have hm := (G.continuous_leftAction u).measurable
  have hf := (f.onSpace_continuous hc).measurable
  let a := G.leftAction u ∘ f.onSpace
  have ha : Measurable a := hm.comp hf
  let _ : IsProbabilityMeasure (K.haar.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  refine ⟨hm,?_⟩
  rw [orbitLaw,Measure.map_map hm hf]
  apply image_unique (hf.measurableEmbedding hi) (K.haar.map a)
  · apply (ae_map_iff ha.aemeasurable (hf.measurableEmbedding hi).measurableSet_range).mpr
    exact Filter.Eventually.of_forall hu
  intro y
  obtain ⟨z,hz⟩ := hn y
  refine ⟨G.leftAction (f.toFun y),⟨(G.continuous_leftAction _).measurable,?_⟩,
    funext (f.onSpace_action y)⟩
  have he : G.leftAction (f.toFun y) ∘ a = a ∘ K.leftAction z := by
    funext x
    simp only [a,Function.comp_apply,onSpace_action,← action_mul,hz]
  rw [Measure.map_map (G.continuous_leftAction _).measurable ha,he,
    ← Measure.map_map ha (K.haar_invariant z).measurable,(K.haar_invariant z).map_eq]

#print axioms onSpace_preserving
#print axioms orbit_invariant
end Hom
end Model
end Cyclic.Orders.Nil
end
