import OrdersControlReweightMean

/-!
# Left translates control the Haar mean

Average out the final central layer, then descend to the truncated
filtration. This avoids imposing any extra structure on the original
test probability. In the cube case its support provides the required
lift to the cube group.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Sampling
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

private theorem average_induction (k : ℕ) (hs : G.step = k)
    (μ : Measure G.Space) [IsProbabilityMeasure μ]
    (F : G.Readout) (z : ℂ) (δ : ℝ) (h : ∀ c, ‖(∫ x, F (G.leftAction c x) ∂μ) - z‖ ≤ δ) :
    ‖(∫ x, F x ∂G.haar) - z‖ ≤ δ := by
  induction k generalizing d with
  | zero =>
    have hz (x : G.Space) : F x = F (G.project 0) := by
      obtain ⟨y,rfl⟩ := G.project_surjective x
      rw [G.level_end (x := y) (by rw [hs];exact G.level_one _)]
    simpa only [hz,integral_const,probReal_univ,one_smul] using h 0
  | succ k ih =>
    obtain ⟨e,J,hJ,π,hπ,_,A,he,_⟩ := G.truncate_readout k (G.topAction.mode F 0)
      (by rw [← hs];exact G.top_fixed F)
    let ν := μ.map hπ.induced
    have hc := hπ.continuous_induced
    let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
    have ht : (∫ y, A y ∂J.haar) = ∫ x, F x ∂G.haar := by
      rw [← hπ.preserving.map_eq,integral_map hc.measurable.aemeasurable A.continuous.aestronglyMeasurable]
      simp only [he,G.top_mean_haar]
    rw [← ht]
    refine ih J hJ ν A ?_
    intro b
    obtain ⟨v,_,rfl⟩ := hπ.onto 1 b (J.level_one b)
    have hA : Continuous (fun x => A (J.leftAction (π.toFun v) x)) :=
      A.continuous.comp (J.continuous_leftAction _)
    rw [show ν = μ.map hπ.induced from rfl,
      integral_map hc.measurable.aemeasurable hA.aestronglyMeasurable]
    simp only [← hπ.induced_action,he]
    exact G.top_mean_bound μ F z δ h v

theorem average_point (μ : Measure G.Space) [IsProbabilityMeasure μ] (P : G.Space → ℂ)
    (hp : Continuous P) (z : ℂ) (δ : ℝ)
    (h : ∀ c, ‖(∫ x, P (G.leftAction c x) ∂μ) - z‖ ≤ δ) :
    ‖(∫ x, P x ∂G.haar) - z‖ ≤ δ :=
  G.average_induction _ rfl μ ⟨P,hp⟩ z δ h

theorem average_cube (a : ℕ) (μ : Measure (Vertex a → G.Space)) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ q ∂μ, q ∈ G.cubes a) (P : (Vertex a → G.Space) → ℂ) (hp : Continuous P)
    (z : ℂ) (δ : ℝ)
    (h : ∀ c : Vertex a → Vec d, G.Cube c →
      ‖(∫ q, P (fun w => G.leftAction (c w) (q w)) ∂μ) - z‖ ≤ δ) :
    ‖(∫ q, P q ∂G.haarCubes a) - z‖ ≤ δ := by
  let M := cubeModel G a
  let f := G.cubeMap a
  have hf : MeasurableEmbedding f := G.cubeMap_embedding a
  let ν := μ.map hf.invFun
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.measurable_invFun.aemeasurable
  have he : ν.map f = μ := by
    rw [show ν = μ.map hf.invFun from rfl,Measure.map_map hf.measurable hf.measurable_invFun]
    have hcomp : f ∘ hf.invFun =ᵐ[μ] id := by
      filter_upwards [hs] with q hq
      rw [← G.range_cubeMap a] at hq
      obtain ⟨p,rfl⟩ := hq
      exact congrArg f (hf.leftInverse_invFun p)
    rw [Measure.map_congr hcomp,Measure.map_id]
  rw [← (G.cubeMap_preserving a).map_eq,integral_map hf.measurable.aemeasurable hp.aestronglyMeasurable]
  refine M.average_point ν (P ∘ f) (hp.comp (G.continuous_cubeMap a)) z δ ?_
  intro u
  have h₁ := h _ (decode_cube G a u)
  have ht : Continuous (fun q : Vertex a → G.Space =>
      P (fun w => G.leftAction (decode G a u w) (q w))) :=
    hp.comp (continuous_pi fun _ => (G.continuous_leftAction _).comp (continuous_apply _))
  rw [← he,integral_map hf.measurable.aemeasurable ht.aestronglyMeasurable] at h₁
  simp only [Function.comp_apply,f,M,G.cubeMap_action]
  exact h₁

#print axioms average_point
#print axioms average_cube
end Cyclic.Orders.Nil.Model
