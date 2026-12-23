import OrdersDescentIntrinsic
import OrdersDenomHaar
import SharpControlProjectionCond
import SharpGowersMatrixWeak

/-! The pullback of a bounded continuous factor test pairs only with
the conditional expectation on the intrinsic quotient. We also identify a
bounded representative on the model receiving the strict quotient map. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model.Strict
open MeasureTheory Filter
open scoped Classical ComplexConjugate NNReal
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {π : G.Hom J}
  (hπ : Strict π) {f : G.Space → ℂ}

include hπ in
theorem sigma_le : quotientSigma G π.kernel ≤ (inferInstance : MeasurableSpace G.Space) := by
  rw [hπ.projected_sigma]
  exact hπ.preserving.measurable.comap_le

theorem pairing_conditional (hf : Integrable f G.haar)
    (B : J.Readout) (hB : ∀ y, ‖B y‖ ≤ 1) :
    G.pairing f (B ∘ hπ.induced) =
      G.pairing G.haar[f | quotientSigma G π.kernel] (B ∘ hπ.induced) := by
  have hm := hπ.sigma_le
  have hq : Measurable[quotientSigma G π.kernel] hπ.induced := by
    rw [hπ.projected_sigma]
    exact Measurable.of_comap_le le_rfl
  have hb : StronglyMeasurable[quotientSigma G π.kernel] (fun x => conj (B (hπ.induced x))) :=
    (Complex.continuous_conj.measurable.comp (B.continuous.measurable.comp hq)).stronglyMeasurable
  have hu : ∀ᵐ x ∂G.haar, ‖conj (B (hπ.induced x))‖ ≤ 1 :=
    Eventually.of_forall fun _ => (Complex.norm_conj _).le.trans (hB _)
  unfold pairing
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_stronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.mul ℝ ℂ).flip hm hb hf 1 hu)

theorem pairing_sq_le_mass (hf : AEStronglyMeasurable f G.haar)
    (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) (B : J.Readout) (hB : ∀ y, ‖B y‖ ≤ 1) :
    ‖G.pairing f (B ∘ hπ.induced)‖^2 ≤
      ∫ x, ‖G.haar[f | quotientSigma G π.kernel] x‖^2 ∂G.haar := by
  rw [hπ.pairing_conditional (Integrable.of_bound hf 1 hb) B hB]
  have hc : Integrable (G.haar[f | quotientSigma G π.kernel]) G.haar := integrable_condExp
  have hs : Integrable (fun x => ‖G.haar[f | quotientSigma G π.kernel] x‖^2) G.haar := by
    apply Integrable.of_bound (hc.norm.aemeasurable.pow_const 2).aestronglyMeasurable 1
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := quotientSigma G π.kernel) hb] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (one_pow _)
  have hi : Integrable (fun x => G.haar[f | quotientSigma G π.kernel] x *
      conj (B (hπ.induced x))) G.haar :=
    hc.mul_bdd (c := 1) ((Complex.continuous_conj.comp
      (B.continuous.comp hπ.continuous_induced)).aestronglyMeasurable)
      (Eventually.of_forall fun x => (Complex.norm_conj _).le.trans (hB _))
  refine Sharp.MatrixCoeff.norm_mean_sq (by simp) hi hs fun x => ?_
  rw [norm_mul,Complex.norm_conj]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hB _)) 2

theorem mass_pushforward (hf : AEStronglyMeasurable f G.haar)
    (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) :
    ∃ g : J.Space → ℂ, Measurable g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      (G.haar[f | quotientSigma G π.kernel] =ᵐ[G.haar] g ∘ hπ.induced) ∧
      (∀ S : Set J.Space, MeasurableSet S →
        (∫ y in S, g y ∂J.haar) = ∫ x in hπ.induced ⁻¹' S, f x ∂G.haar) ∧
      (∫ x, ‖G.haar[f | quotientSigma G π.kernel] x‖^2 ∂G.haar) =
        ∫ y, ‖g y‖^2 ∂J.haar := by
  have he : f =ᵐ[G.haar] Coord.clip ∘ f := hb.mono fun _ hx => (Coord.clip_eq hx).symm
  obtain ⟨g,hg,hu,hgq⟩ := Sharp.Transfer.projected_rep G.haar hπ.induced
    (f := Coord.clip ∘ f) (fun x => Coord.norm_clip (f x))
  have h : G.haar[f | quotientSigma G π.kernel] =ᵐ[G.haar] g ∘ hπ.induced := by
    rw [hπ.projected_sigma]
    exact (condExp_congr_ae he).trans hgq
  refine ⟨g,hg,hu,h,?_,?_⟩
  · intro S hS
    have hpre : MeasurableSet[quotientSigma G π.kernel] (hπ.induced ⁻¹' S) := by
      rw [hπ.projected_sigma]
      exact MeasurableSpace.measurableSet_comap.mpr ⟨S,hS,rfl⟩
    rw [← hπ.preserving.map_eq,
      setIntegral_map hS hg.aestronglyMeasurable hπ.preserving.measurable.aemeasurable,
      ← setIntegral_condExp hπ.sigma_le (Integrable.of_bound hf 1 hb) hpre]
    exact integral_congr_ae (ae_restrict_of_ae h.symm)
  · rw [hπ.projected_sigma] at h ⊢
    exact Sharp.Transfer.mass_of_conditional hπ.preserving hg h

#print axioms pairing_conditional
#print axioms pairing_sq_le_mass
#print axioms mass_pushforward
end Cyclic.Orders.Nil.Model.Strict
end
