import OrdersGowersHaar
import OrdersDescentMode

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset
open scoped Classical
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)

lemma permute_face (σ : Equiv.Perm (Fin a)) (s t : Vertex a) (x : Vec d) :
    face s t x ∘ σ.finsetCongr.symm = face (σ.finsetCongr s) (σ.finsetCongr t) x := by
  funext w
  obtain ⟨u,rfl⟩ := σ.finsetCongr.surjective w
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  simp only [Equiv.finsetCongr_apply,
    face,map_subset_map,disjoint_map]

lemma permute_cube (σ : Equiv.Perm (Fin a)) {c : Vertex a → Vec d} (hc : G.Cube c) :
    G.Cube (c ∘ σ.finsetCongr.symm) := by
  induction hc with
  | @basic s t hst x hx =>
    rw [permute_face]
    apply Cube.basic
    · exact (disjoint_map _).mpr hst
    simpa only [Equiv.finsetCongr_apply,card_map] using hx
  | mul _ _ ih ih' => exact ih.mul ih'
  | inv _ ih => exact ih.inv

lemma permute_preserving (σ : Equiv.Perm (Fin a)) :
    MeasurePreserving (fun x : Vertex a → G.Space => x ∘ σ.finsetCongr.symm)
      (G.haarCubes a) (G.haarCubes a) := by
  let f := fun x : Vertex a → G.Space => x ∘ σ.finsetCongr.symm
  have hm : Measurable f := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have : IsProbabilityMeasure ((G.haarCubes a).map f) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm,G.haarCubes_unique a _ ?_ ?_⟩
  · apply (ae_map_iff hm.aemeasurable (G.compact_cubes a).measurableSet).mpr
    filter_upwards [G.ae_cubes a] with x hx
    obtain ⟨c,hc,hx⟩ := hx
    exact ⟨_,G.permute_cube σ hc,fun w => hx _⟩
  intro c hc
  have hu : G.Cube (c ∘ σ.finsetCongr) := by
    simpa only [← Equiv.finsetCongr_symm,Equiv.symm_symm] using G.permute_cube σ.symm hc
  apply equivariant_map hm (G.haarCubes_invariant a hu)
    (G.haarCubes_invariant a hc).measurable
  intro x
  funext w
  simp only [f,Function.comp_apply,Equiv.apply_symm_apply]

theorem mixed_permute (σ : Equiv.Perm (Fin a)) {F : Vertex a → G.Space → ℂ}
    (hf : ∀ w, Continuous (F w)) : G.mixed a (F ∘ σ.finsetCongr.symm) = G.mixed a F := by
  have hm := G.permute_preserving σ
  have he := integral_map (μ := G.haarCubes a) hm.measurable.aemeasurable
    (G.productAt_continuous (F := F ∘ σ.finsetCongr.symm) (fun _ => hf _)).aestronglyMeasurable
  rw [hm.map_eq] at he
  rw [mixed,he,mixed]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  unfold productAt
  apply Fintype.prod_equiv σ.finsetCongr.symm
  intro w
  simp only [Function.comp_apply,Equiv.finsetCongr_symm,Equiv.finsetCongr_apply,card_map]

#print axioms mixed_permute
end Cyclic.Orders.Nil.Model
end
