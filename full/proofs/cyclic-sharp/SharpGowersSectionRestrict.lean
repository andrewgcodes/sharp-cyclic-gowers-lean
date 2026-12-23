import SharpGowersSignalScalar
import SharpGowersSection

/-! Restriction to the identity coset after an arbitrary measurable
measure-preserving additive splitting. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}

variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]
  [AddCommGroup Y] [AddCommGroup T] [MeasurableAdd₂ Y] [MeasurableAdd₂ T]
  {μ : Measure Y} {ν : Measure T} [SFinite μ] [IsProbabilityMeasure ν]
  [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
  {B : Set (Ext M)} {R ρ ε : ℝ}

open Signal

theorem Data.scalar_max (h : Data M P Q)
    (σ : T →+ Ext M) (hσ : Measurable σ) (y : Ext M) :
    (∫ t, rms (Ext.μ M) (J Q) (y+σ t)^2 ∂ν) ≤ ∫ t, rms (Ext.μ M) (J Q) (σ t)^2 ∂ν := by
  have h1 := h.frame.swap (ν := ν) (τ := fun t => y+σ t) (measurable_const.add hσ)
  have h2 := h.frame.swap (ν := ν) hσ
  rw [h1.2,h2.2]
  exact integral_mono h1.1.integral_prod_right h2.1.integral_prod_right
    (fun q => h.integral_side_max ν σ hσ y q)

theorem Data.restrict (h : Data M P Q) (e : Ext M ≃+ Y × T)
    (he : MeasurePreserving e (Ext.μ M) (μ.prod ν)) (hem : Measurable e.symm)
    (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (hB : MeasurableSet B) (hf : Ext.μ M B ≠ ⊤) (hsize : (Ext.μ M).real B ≤ R)
    (hfib : ∀ᵐ y ∂μ, Restriction.fibre ν (e.symm ⁻¹' B) y = 0 ∨
      ρ ≤ Restriction.fibre ν (e.symm ⁻¹' B) y)
    (hc : ε ≤ (pairing (Ext.μ M) (J Q) B).re) :
    ρ*ε^2/R^4 ≤ ∫ t, ∫ q, ‖S (Ext.μ M) (J Q) (e.symm (0,t)) q‖^2
      ∂(Ext.μ M).prod (Ext.μ M) ∂ν := by
  let e' : Ext M ≃ᵐ Y × T := ⟨e.toEquiv,he.measurable,hem⟩
  have ht : MeasurePreserving e.symm (μ.prod ν) (Ext.μ M) := MeasurePreserving.symm e' he
  let σ : T →+ Ext M := e.symm.toAddMonoidHom.comp (AddMonoidHom.inr Y T)
  have hσ : Measurable σ := hem.comp (measurable_const.prodMk measurable_id)
  let r := rms (Ext.μ M) (J Q)
  let b := Overlap.sb (Ext.μ M) (envelope (value M Q)) B
  have hle (z : Y × T) : b (e.symm z) ≤ Restriction.overlap (μ.prod ν) (e.symm ⁻¹' B) z := by
    apply le_trans (h.frame.dominated.sb_le hB hf _)
    apply le_of_eq
    rw [Restriction.overlap,Restriction.overlap,
      ← ht.measureReal_preimage (Restriction.overlap_set hB _).nullMeasurableSet]
    congr 1
    ext x
    simp [map_add]
  have hside (y : Y) : (∫ t, r (e.symm (y,t))^2 ∂ν) ≤ ∫ t, r (e.symm (0,t))^2 ∂ν := by
    have h0 (t : T) : e.symm (y,0) + σ t = e.symm (y,t) := by
      change e.symm (y,0) + e.symm (0,t) = _
      rw [← map_add]
      simp
    have hx := h.scalar_max (ν := ν) σ hσ (e.symm (y,0))
    simp only [h0] at hx
    exact hx
  simp only [← rms_sq]
  refine Restriction.restrict μ ν (e.symm ⁻¹' B) (r ∘ e.symm) (b ∘ e.symm)
    hR hρ hε (hem hB) ?_ ?_ hfib ?_ (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
    (Eventually.of_forall hle) ?_ ?_ (Eventually.of_forall hside)
  · rwa [ht.measure_preimage hB.nullMeasurableSet]
  · rwa [ht.measureReal_preimage hB.nullMeasurableSet]
  · exact (h.frame.dominated.sb_measurable hB).comp hem
  · exact (ht.integrable_comp h.frame.rms_int.aestronglyMeasurable).mpr h.frame.rms_int
  · have hv := (hc.trans (Complex.re_le_norm _)).trans (h.frame.comparison hB)
    exact hv.trans_eq (ht.integral_comp e'.symm.measurableEmbedding (fun x => b x * r x)).symm

#print axioms Data.restrict
end Cyclic.Sharp.Lifted
