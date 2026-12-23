import OrdersGowersHaarBool
import OrdersNetworkHaar

/-! Each face has the lower-dimensional Haar law. This follows from
the lifting of diagonal translations and uniqueness on the compact
cube space, without any left action of a fundamental domain. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


lemma equivariant_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {f : X → Y} (hf : Measurable f) {S : X → X} (hs : MeasurePreserving S μ μ)
    {T : Y → Y} (ht : Measurable T) (he : ∀ x, T (f x) = f (S x)) :
    MeasurePreserving T (μ.map f) (μ.map f) := by
  refine ⟨ht,?_⟩
  rw [Measure.map_map ht hf,show T ∘ f = f ∘ S from funext he,
    ← Measure.map_map hf hs.measurable,hs.map_eq]

theorem face_preserving (j : Vertex a → Vertex (a+1))
    (hj : ∀ c : Vertex (a+1) → Vec d, G.Cube c → G.Cube (c ∘ j))
    (he : ∀ c : Vertex a → Vec d, G.Cube c →
      ∃ u : Vertex (a+1) → Vec d, G.Cube u ∧ ∀ w, u (j w) = c w) :
    MeasurePreserving (fun x : Vertex (a+1) → G.Space => x ∘ j)
      (G.haarCubes (a+1)) (G.haarCubes a) := by
  let f := fun (x : Vertex (a+1) → G.Space) => x ∘ j
  have hm : Measurable f := measurable_pi_lambda _ (fun w => measurable_pi_apply (j w))
  have : IsProbabilityMeasure ((G.haarCubes (a+1)).map f) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm,G.haarCubes_unique a _ ?_ ?_⟩
  · apply (ae_map_iff hm.aemeasurable (G.compact_cubes a).measurableSet).mpr
    filter_upwards [G.ae_cubes (a+1)] with x hx
    obtain ⟨c,hc,hx⟩ := hx
    exact ⟨_,hj c hc,fun w => hx _⟩
  · intro c hc
    obtain ⟨u,hu,hj⟩ := he c hc
    apply equivariant_map hm (G.haarCubes_invariant (a+1) hu)
      (G.haarCubes_invariant a hc).measurable
    intro x
    funext w
    simp only [f,Function.comp_apply,hj]

variable (i : Fin (a+1))

theorem lower_preserving :
    MeasurePreserving (side₀ i) (G.haarCubes (a+1)) (G.haarCubes a) := by
  apply G.face_preserving (lower i) (fun _ => G.cube_lower i)
  intro c hc
  exact ⟨_,G.cube_repeat i hc,fun w => by simp⟩

theorem upper_preserving :
    MeasurePreserving (side₁ i) (G.haarCubes (a+1)) (G.haarCubes a) := by
  apply G.face_preserving (upper i) (fun _ => G.cube_upper i)
  intro c hc
  exact ⟨_,G.cube_repeat i hc,fun w => by simp⟩

def cutFaces {Y : Type} (x : Vertex (a+1) → Y) := (side₀ i x,side₁ i x)

lemma continuous_cutFaces {Y : Type} [TopologicalSpace Y] :
    Continuous (cutFaces (Y := Y) i) :=
  (side₀_continuous i).prodMk (side₁_continuous i)

def faceLaw := (G.haarCubes (a+1)).map (cutFaces i)

lemma cutFaces_preserving : MeasurePreserving (cutFaces i) (G.haarCubes (a+1)) (G.faceLaw i) :=
  ⟨(continuous_cutFaces i).measurable,rfl⟩

instance faceLaw_prob : IsProbabilityMeasure (G.faceLaw i) :=
  Measure.isProbabilityMeasure_map (G.cutFaces_preserving i).measurable.aemeasurable

lemma faceLaw_fst : MeasurePreserving Prod.fst (G.faceLaw i) (G.haarCubes a) := by
  refine ⟨measurable_fst,?_⟩
  rw [faceLaw,Measure.map_map measurable_fst (G.cutFaces_preserving i).measurable]
  exact (G.lower_preserving i).map_eq

lemma faceLaw_snd : MeasurePreserving Prod.snd (G.faceLaw i) (G.haarCubes a) := by
  refine ⟨measurable_snd,?_⟩
  rw [faceLaw,Measure.map_map measurable_snd (G.cutFaces_preserving i).measurable]
  exact (G.upper_preserving i).map_eq

lemma ae_faceLaw :
    ∀ᵐ p ∂G.faceLaw i, p ∈ cutFaces i '' G.cubes (a+1) := by
  have hm := (G.compact_cubes (a+1)).image (continuous_cutFaces i)
  apply (ae_map_iff (G.cutFaces_preserving i).measurable.aemeasurable hm.measurableSet).mpr
  exact (G.ae_cubes _).mono fun _ hx => Set.mem_image_of_mem _ hx

#print axioms lower_preserving
#print axioms upper_preserving
#print axioms ae_faceLaw

end Cyclic.Orders.Nil.Model
end
