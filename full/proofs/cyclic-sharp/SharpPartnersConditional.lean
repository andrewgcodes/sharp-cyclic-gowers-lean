import SharpControlQuotient
import SharpGowersMatrixWeak

/-! A test constant on the kernel pairs only with the conditional mean.
Both the pairing identity and the sharp mass bound hold before choosing
any model of the quotient. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord MeasureTheory Filter
open scoped ComplexConjugate NNReal
set_option autoImplicit false

variable {d : ℕ} {G : Model d} {P : Vec d → Prop} {f J : G.Space → ℂ} {η : ℝ}

lemma kernelSigma_le (G : Model d) (P : Vec d → Prop) :
    kernelSigma G P ≤ (inferInstance : MeasurableSpace G.Space) :=
  fun _ hs => hs.1

lemma constantAlong.measurable (hi : constantAlong G P J) (hJ : Measurable J) :
    Measurable[kernelSigma G P] J :=
  fun t ht => ⟨hJ ht,fun x k hk => congrArg (fun z => z ∈ t) (hi x k hk)⟩

lemma pairing_conditional (hf : Integrable f G.haar) (hJ : Measurable J)
    (hu : ∀ x, ‖J x‖ ≤ 1) (hi : constantAlong G P J) :
    (∫ x, f x * conj (J x) ∂G.haar) =
      ∫ x, G.haar[f | kernelSigma G P] x * conj (J x) ∂G.haar := by
  have hm := kernelSigma_le G P
  have hK : StronglyMeasurable[kernelSigma G P] (fun x => conj (J x)) :=
    (Complex.continuous_conj.measurable.comp (hi.measurable hJ)).stronglyMeasurable
  have hb : ∀ᵐ x ∂G.haar, ‖conj (J x)‖ ≤ 1 :=
    Eventually.of_forall fun x => (Complex.norm_conj _).le.trans (hu x)
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_stronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.mul ℝ ℂ).flip hm hK hf 1 hb)

private lemma integrable_test_product (hf : Integrable f G.haar) (hJ : Measurable J)
    (hu : ∀ x, ‖J x‖ ≤ 1) : Integrable (fun x => f x * conj (J x)) G.haar :=
  hf.mul_bdd (c := 1) (Complex.continuous_conj.measurable.comp hJ).aestronglyMeasurable
    (Eventually.of_forall fun x => (Complex.norm_conj _).le.trans (hu x))

theorem pairing_sq_le_mass (hf : AEStronglyMeasurable f G.haar)
    (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) (hJ : Measurable J) (hu : ∀ x, ‖J x‖ ≤ 1)
    (hi : constantAlong G P J) :
    ‖∫ x, f x * conj (J x) ∂G.haar‖^2 ≤
      ∫ x, ‖G.haar[f | kernelSigma G P] x‖^2 ∂G.haar := by
  rw [pairing_conditional (Integrable.of_bound hf 1 hb) hJ hu hi]
  have hc : Integrable (G.haar[f | kernelSigma G P]) G.haar := integrable_condExp
  have hs : Integrable (fun x => ‖G.haar[f | kernelSigma G P] x‖^2) G.haar := by
    apply Integrable.of_bound (hc.norm.aemeasurable.pow_const 2).aestronglyMeasurable 1
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := kernelSigma G P) hb] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (one_pow _)
  refine MatrixCoeff.norm_mean_sq (by simp) (integrable_test_product hc hJ hu) hs fun x => ?_
  rw [norm_mul,Complex.norm_conj]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hu x)) 2

theorem approx_mass (hf : AEStronglyMeasurable f G.haar)
    (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) (hJ : Measurable J) (hu : ∀ x, ‖J x‖ ≤ 1)
    (hi : constantAlong G P J) (F : Regular.Readout G)
    (he : (∫ x, ‖f x - F x‖ ∂G.haar) ≤ η)
    (hc : 2*η ≤ ‖∫ x, F x * conj (J x) ∂G.haar‖) :
    η^2 ≤ ∫ x, ‖G.haar[f | kernelSigma G P] x‖^2 ∂G.haar := by
  have hη : 0 ≤ η := (integral_nonneg (fun _ => norm_nonneg _)).trans he
  have hF : Integrable (fun x => F x) G.haar :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi := Integrable.of_bound hf 1 hb
  have hdiff : ‖(∫ x, F x * conj (J x) ∂G.haar) - ∫ x, f x * conj (J x) ∂G.haar‖ ≤ η := by
    rw [← integral_sub (integrable_test_product hF hJ hu) (integrable_test_product hfi hJ hu)]
    apply (norm_integral_le_integral_norm _).trans
    refine le_trans ?_ he
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hfi.sub hF).norm
    filter_upwards with x
    simp only [Pi.sub_apply,← sub_mul,norm_mul,Complex.norm_conj,norm_sub_rev (F x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x)
  have ht := norm_le_norm_sub_add (∫ x, F x * conj (J x) ∂G.haar)
    (∫ x, f x * conj (J x) ∂G.haar)
  exact (pow_le_pow_left₀ hη (by linarith) 2).trans (pairing_sq_le_mass hf hb hJ hu hi)

#print axioms pairing_conditional
#print axioms pairing_sq_le_mass
#print axioms approx_mass

/-- The mass is the squared norm on the actual compact factor.  The
representative also integrates to the original signal on every fibre
preimage, characterizing it without a chosen version of conditional
expectation. -/
theorem Represents.mass_pushforward {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {q : G.Space → Y} (hq : Represents G P q)
    (hf : AEStronglyMeasurable f G.haar) (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) :
    ∃ g : Y → ℂ, Measurable g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      (G.haar[f | kernelSigma G P] =ᵐ[G.haar] g ∘ q) ∧
      (∀ S : Set Y, MeasurableSet S →
        (∫ y in S, g y ∂G.haar.map q) = ∫ x in q ⁻¹' S, f x ∂G.haar) ∧
      (∫ x, ‖G.haar[f | kernelSigma G P] x‖^2 ∂G.haar) =
        ∫ y, ‖g y‖^2 ∂G.haar.map q := by
  have hs : kernelSigma G P = MeasurableSpace.comap q (inferInstance : MeasurableSpace Y) :=
    hq.sigma.trans (by rw [BorelSpace.measurable_eq (α := Y)])
  have he : f =ᵐ[G.haar] Coord.clip ∘ f := hb.mono fun _ hx => (Coord.clip_eq hx).symm
  obtain ⟨g,hg,hu,hgq⟩ := projected_rep G.haar q (f := Coord.clip ∘ f)
    (fun x => Coord.norm_clip (f x))
  have h : G.haar[f | kernelSigma G P] =ᵐ[G.haar] g ∘ q := by
    rw [hs]
    exact (condExp_congr_ae he).trans hgq
  refine ⟨g,hg,hu,h,?_,?_⟩
  · intro S hS
    have hpre : MeasurableSet[kernelSigma G P] (q ⁻¹' S) := by
      rw [hs]
      exact MeasurableSpace.measurableSet_comap.mpr ⟨S,hS,rfl⟩
    rw [setIntegral_map hS hg.aestronglyMeasurable hq.continuous.measurable.aemeasurable,
      ← setIntegral_condExp (kernelSigma_le G P) (Integrable.of_bound hf 1 hb) hpre]
    exact integral_congr_ae (ae_restrict_of_ae h.symm)
  · have hp : MeasurePreserving q G.haar (G.haar.map q) := ⟨hq.continuous.measurable,rfl⟩
    rw [hs] at h ⊢
    exact mass_of_conditional hp hg h

#print axioms Represents.mass_pushforward

end Cyclic.Sharp.Transfer
end
