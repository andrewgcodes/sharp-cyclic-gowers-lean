import SharpPartnersE2Vector
import SharpCoordDualParseval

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

variable (h : Data M P Q) (hg : Gauge M Q (v i) (β i b))
include h hg

lemma kernel_meas (z : Torus s) : Measurable (correctedK M Q (v i) (β i b) z) := by
  have ht := Ext.measurable_sectionRep M
  have he := hg.measurable.comp ((measurable_const (a := z)).prodMk ht)
  exact (measurable_e.comp he).mul ((h.meas.comp ht).mul
    (Complex.continuous_conj.measurable.comp (h.meas.comp (ht.add measurable_const))))

omit hg in
lemma kernel_norm (i : Primitive d s) (b : LinearMap.BilinForm ℝ (Vec d)) (z : Torus s)
    (x : Ext M) :
    ‖correctedK M Q (v i) (β i b) z x‖ =
      ‖Signal.envelope (value M Q) (Ext.lift M (v i z)) x‖ := by
  rw [correctedK,modulated,norm_mul,Twist.phase_norm,one_mul,Gowers.delta,norm_mul,
    Complex.norm_conj,h.norm_lift (Ext.sectionRep x + v i z),map_add,Ext.lift_sectionRep,
    Signal.envelope_norm]
  rfl

theorem fibre (z : Torus s) :
    Integrable (fun ξ => ‖Ext.hat (correctedK M Q (v i) (β i b) z) ξ‖^2) (Ext.μ Mᵀ) ∧
    (∫ ξ, ‖Ext.hat (correctedK M Q (v i) (β i b) z) ξ‖^2 ∂Ext.μ Mᵀ) ≤ 1 := by
  have hm := kernel_meas h hg z
  have hi : Integrable (correctedK M Q (v i) (β i b) z) (Ext.μ M) := by
    rw [← integrable_norm_iff hm.aestronglyMeasurable]
    simp only [kernel_norm h]
    exact (h.frame.dominated.kernel_int _).norm
  have h2 : Integrable (fun x => ‖correctedK M Q (v i) (β i b) z x‖^2) (Ext.μ M) := by
    simp only [kernel_norm h]
    exact h.frame.dominated.kernel_power_int _
  obtain ⟨hf,he⟩ := Ext.parseval_integrable hm hi h2
  refine ⟨hf,?_⟩
  rw [he]
  simp only [kernel_norm h]
  exact h.frame.dominated.kernel_power _

theorem weight_integrable (hp : Period M Q i b τ) :
    Integrable (weight M Q i b τ) (Bundle.μ τ (Ext.μ Mᵀ)) := by
  have hm : Measurable (fun q : Torus s × Ext.Dual M => weight M Q i b τ (Bundle.mk τ q.1 q.2)) :=
    weight_meas h hg hp
  apply (integrable_prod_iff (μ := haar s) (ν := Ext.μ Mᵀ) hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun z => (fibre h hg z).1,?_⟩
  apply Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1
  refine Eventually.of_forall fun z => ?_
  simp only [weight,Bundle.mk_base,Bundle.mk_label,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (fibre h hg z).2

theorem weight_mass (hp : Period M Q i b τ) :
    (∫ a, weight M Q i b τ a ∂Bundle.μ τ (Ext.μ Mᵀ)) ≤ 1 := by
  have hw := weight_integrable h hg hp
  rw [Bundle.integral _ _ hw]
  have hi : Integrable (fun z => ∫ ξ, weight M Q i b τ (Bundle.mk τ z ξ) ∂Ext.μ Mᵀ) (haar s) :=
    (show Integrable (fun q : Torus s × Ext.Dual M => weight M Q i b τ (Bundle.mk τ q.1 q.2))
      ((haar s).prod (Ext.μ Mᵀ)) from hw).integral_prod_left
  exact (integral_mono hi (integrable_const (1:ℝ)) (fun z => (fibre h hg z).2)).trans_eq
    (by simp)

#print axioms fibre
#print axioms weight_integrable
#print axioms weight_mass

end Lifted.E2
end Cyclic.Sharp
end
