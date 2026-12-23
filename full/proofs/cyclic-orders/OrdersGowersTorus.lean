import OrdersGowersStable
import OrdersGowersScore

/-! The Haar identities extend to unit-bounded measurable classes.
A null set may affect an individual torus fibre, so first take the
joint translation measure before passing to partial coefficients. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp
open scoped Classical ComplexConjugate BigOperators ENNReal
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [MeasurableSpace X] {J t : ℕ}
variable {f g : X → ℂ} {F : Args J X → X → ℂ}

open Filter UnitAddTorus
variable [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
  {i : Torus t →+ X}

lemma orbit_preserving (hi : Measurable i) :
    MeasurePreserving (fun p : X × Torus t => p.1 + i p.2) (m.prod (haar t)) m := by
  have hm : Measurable (fun p : X × Torus t => p.1+i p.2) :=
    measurable_fst.add (hi.comp measurable_snd)
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS,Measure.prod_apply_symm (hm hS)]
  have he (v : Torus t) : m ((fun x => (x,v)) ⁻¹' ((fun p : X × Torus t =>
      p.1+i p.2) ⁻¹' S)) = m S :=
    (measurePreserving_add_right m (i v)).measure_preimage hS.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

lemma orbit_congr (hi : Measurable i) (h : f =ᵐ[m] g) :
    ∀ᵐ x ∂m, ∀ᵐ v ∂haar t, f (x+i v) = g (x+i v) := by
  have he : ∀ᵐ p : X × Torus t ∂m.prod (haar t), f (p.1+i p.2) = g (p.1+i p.2) :=
    (orbit_preserving m hi).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod he

theorem power_congr (hi : Measurable i) (h : f =ᵐ[m] g) (k : Z t) :
    power m i f k = power m i g k := by
  apply integral_congr_ae
  filter_upwards [orbit_congr m hi h] with x hx
  have he : partialCoeff i f k x = partialCoeff i g k x := by
    rw [partialCoeff,partialCoeff,coeff_integral,coeff_integral]
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    rw [hv]
  exact congrArg (fun z : ℂ => ‖z‖^2) he

theorem energy_congr (hi : Measurable i) (h : f =ᵐ[m] g) :
    energy m i f = energy m i g := by
  rw [energy_eq_power, energy_eq_power, power_congr m hi h]

theorem score_congr (hi : Measurable i) {G : Args J X → X → ℂ}
    (h : ∀ a, F a =ᵐ[m] G a) : score m i F = score m i G :=
  integral_congr_ae (Eventually.of_forall fun a => energy_congr m hi (h a))

theorem avg_eq_ae (J : ℕ) (hf : AEStronglyMeasurable f m) (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1) :
    ‖avg m (J+1) f‖ = ∫ a, ‖∫ x, derivs f a x ∂m‖^2 ∂law m J := by
  obtain ⟨g,hg,hc,he⟩ := unit_representative hf hb
  rw [avg_congr m (J+1) he,avg_eq m J hg hc]
  exact integral_congr_ae (Eventually.of_forall fun a =>
    congrArg (fun z : ℂ => ‖z‖^2) (integral_congr_ae (derivs_congr m a he.symm)))

theorem avg_le_score_ae (J : ℕ) (hi : Measurable i) (hf : AEStronglyMeasurable f m)
    (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1) : ‖avg m (J+1) f‖ ≤ score m i (derivs (J := J) f) := by
  obtain ⟨g,hg,hc,he⟩ := unit_representative hf hb
  rw [avg_congr m (J+1) he,score_congr m hi (G := derivs (J := J) g)
    (fun a => derivs_congr m a he)]
  exact avg_le_score m J hi hg hc

#print axioms avg_eq_ae
#print axioms avg_le_score_ae
#print axioms score_more
#print axioms derivs_family

end Cyclic.Orders.Toral
end
