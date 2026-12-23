import SharpPartnersE2Mass
import SharpPartnersBundleSquare

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Lifted.E2
open Coord Vertical
open scoped ComplexConjugate InnerProductSpace

variable {d m s n : ℕ} {M : Mat d m} {P : Z d → Cover d m → ℝ}
variable {Q : Cover d m → ℂ} {i : Primitive d s} {b : LinearMap.BilinForm ℝ (Vec d)}
variable {τ : Z s →+ Ext.Dual M}

lemma fourth (hi : Integrable (fun a => weight M Q i b τ a ^ 2) (Bundle.μ τ (Ext.μ Mᵀ))) :
    (∫ a, weight M Q i b τ a ^ 2 ∂Bundle.μ τ (Ext.μ Mᵀ)) =
      ∫ z, ∫ ξ, ‖Ext.hat (correctedK M Q (v i) (β i b) z) ξ‖^4 ∂Ext.μ Mᵀ ∂haar s := by
  rw [Bundle.integral _ _ hi]
  simp only [weight,Bundle.mk_base,Bundle.mk_label,← pow_mul]

lemma fourth_on (hi : Integrable (fun a => weight M Q i b τ a ^ 2) (Bundle.μ τ (Ext.μ Mᵀ)))
    (D : Set (Ext.Dual M)) (hD : MeasurableSet D) :
    (∫ a in {a : Bundle τ | a.label ∈ D}, weight M Q i b τ a ^ 2 ∂Bundle.μ τ (Ext.μ Mᵀ)) =
      ∫ z, ∫ ξ in D, ‖Ext.hat (correctedK M Q (v i) (β i b) z) ξ‖^4 ∂Ext.μ Mᵀ ∂haar s := by
  have h : MeasurableSet {a : Bundle τ | a.label ∈ D} := (Bundle.measurable_label τ) hD
  rw [← integral_indicator h,Bundle.integral _ _ (hi.indicator h)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_indicator hD]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ D <;> simp only [Set.indicator,Set.mem_ofPred_eq,Bundle.mk_label,hξ,
    if_true,if_false,weight,Bundle.mk_base,← pow_mul]

theorem capture : Capture := by
  obtain ⟨C,hC⟩ := Bundle.matrix_capture_sq
  refine ⟨C,?_⟩
  intro d m s n M P Q i b τ hn h hg hp hs
  have hw := weight_meas h hg hp
  have hi := weight_integrable h hg hp
  have h₀ : ∀ a, 0 ≤ weight M Q i b τ a := fun _ => sq_nonneg _
  have h₁ := weight_bound h hg hp
  have hi' := Bundle.square_integrable hw hi h₀ h₁
  have hm := weight_mass h hg hp
  rw [← fourth hi'] at hs
  obtain ⟨ha,hd⟩ := hC hn hw hi h₀ h₁ hm hs (vector h hg) (vector_weak h hg τ)
    (vector_bound h hg) (vector_overlap h hg hp)
  refine ⟨ha,?_⟩
  intro r g hmeas hzero
  obtain ⟨W,hW,hcap⟩ := hd g hmeas hzero
  exact ⟨W,hW,hcap.trans_eq (fourth_on hi' {ξ | g ξ ∈ W} (hmeas W.measurableSet))⟩

#print axioms capture

end Lifted.E2
end Cyclic.Sharp
end
