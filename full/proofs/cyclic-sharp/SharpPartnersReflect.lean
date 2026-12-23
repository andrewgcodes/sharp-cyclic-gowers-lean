import SharpPartnersReflectMasks

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]
  {p : G → ℝ} {f : G → ℂ} {T : Param G → ℂ} {F : Family G}

variable {B : Set G} {δ : ℝ}

/-- A common pointwise majorant is enough. In particular the mixed
inequality applies to independently chosen measurable vertex masks. -/
theorem masked_gcs (hT : Phase T) (hp : Star.Base m p)
    (hm : ∀ v, Measurable (F v)) (hb : ∀ v x, ‖F v x‖ ≤ (p x)^(5/16:ℝ)) :
    ‖mixed m T F‖^16 ≤ ∏ v, ‖mixed m T (same (F v))‖ :=
  gcs hp hT ⟨hm,hb⟩

omit [MeasurableNeg G] [m.IsAddLeftInvariant] [SFinite m] [MeasurableAdd₂ G] in
lemma signed_eq (hB : MeasurableSet B) :
    Star.signed m (integrand T (same f)) B = (mixed m T (atBase f B)).re := by
  unfold Star.signed mixed
  rw [base_identity,integral_indicator (measurable_fst hB)]

/-- One reflection retains the square of the original signed contribution
and puts no restriction on the other fourteen vertices. -/
theorem edge_lower (hT : Phase T) (hf : Measurable f) (hp : Star.Base m (Star.power f))
    (hB : MeasurableSet B) (hδ : 0 ≤ δ)
    (he : δ ≤ Star.signed m (integrand T (same f)) B) (i : Fin 4) :
    δ^2 ≤ (∫ z in edge B i, integrand T (same f) z ∂law m).re := by
  rw [signed_eq hB] at he
  apply (pow_le_pow_left₀ hδ (he.trans (Complex.re_le_norm _)) 2).trans
  have hr := reflect_signed hp hT (base_mask hB hf) i
  rw [mixed,mixed,edge_identity,integral_indicator (measurable_edge hB i)] at hr
  exact hr

omit [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant] [SFinite m] in
lemma internal_bound (hT : Phase T) (hu : ∀ x, ‖f x‖ ≤ 1) (B : Set G) (z : Param G) :
    ‖integrand T (same (B.indicator f)) z‖ ≤ (internal B).indicator (fun _ => (1:ℝ)) z := by
  rw [internal_identity]
  by_cases hz : z ∈ internal B
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,integrand_norm hT]
    exact prod_le_one (fun v _ => norm_nonneg _) (fun v _ => hu _)
  · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,norm_zero]

lemma internal_upper (hT : Phase T) (hf : Measurable f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hp : Star.Base m (Star.power f)) (hB : MeasurableSet B) :
    ENNReal.ofReal ‖mixed m T (same (B.indicator f))‖ ≤ law m (internal B) := by
  have h : Masked (Star.power f) (same (B.indicator f)) := by
    have hm : same (B.indicator f) = mask (fun _ => True) B f := by funext v; simp [same,mask]
    rw [hm]
    exact masked hB hf _
  have hi := (integrand_integrable hT hp h).norm
  apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => norm_nonneg _)),
    ← lintegral_indicator_one (measurable_internal hB)]
  apply lintegral_mono
  intro z
  apply (ENNReal.ofReal_le_ofReal (internal_bound hT hu B z)).trans_eq
  simp only [Set.indicator_apply,Pi.one_apply]
  split <;> simp

theorem internal_lower (hT : Phase T) (hf : Measurable f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hp : Star.Base m (Star.power f)) (hB : MeasurableSet B) (hδ : 0 ≤ δ)
    (he : δ ≤ Star.signed m (integrand T (same f)) B) :
    ENNReal.ofReal (δ^16) ≤ law m (internal B) := by
  rw [signed_eq hB] at he
  apply le_trans _ (internal_upper hT hf hu hp hB)
  apply ENNReal.ofReal_le_ofReal
  apply (pow_le_pow_left₀ hδ (he.trans (Complex.re_le_norm _)) 16).trans
  have h := gcs_one hp hT (base_mask hB hf) ∅
  simpa only [atBase,if_true] using h

theorem consequences (hT : Phase T) (hf : Measurable f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (ht : Star.Base m (Star.square f)) (hB : MeasurableSet B) (hδ : 0 ≤ δ)
    (he : δ ≤ Star.signed m (integrand T (same f)) B) :
    ENNReal.ofReal (δ^16) ≤ law m (internal B) ∧
      ∀ i : Fin 4, δ^2 ≤ (∫ z in edge B i, integrand T (same f) z ∂law m).re := by
  have hp := Star.base_power hf hu ht
  exact ⟨internal_lower hT hf hu hp hB hδ he, edge_lower hT hf hp hB hδ he⟩

#print axioms masked_gcs
#print axioms edge_lower
#print axioms internal_lower
#print axioms consequences

end Cyclic.Sharp.Reflect
end
