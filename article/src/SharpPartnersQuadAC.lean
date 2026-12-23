import SharpPartnersMeasureMin
import SharpPartnersQuadApprox
import SharpNetworkEuclid

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

open QuadratureProof
variable {d n : ℕ} {μ : Measure (E d)} {ν : Measure (Four (E d))} {p : E d → ℝ}

theorem envelope_eq (hp : ∀ x, 0 ≤ p x) :
    envelope (fun x => ENNReal.ofReal (p x)) =
      (fun z => ENNReal.ofReal (joint p z)) := by
  funext z
  simp only [envelope,tensor3,complete4,omit1,omit2,omit3,joint,dens,triple,
    ENNReal.ofReal_min,mul_assoc,ENNReal.ofReal_mul (hp _)]

lemma Coupling.joint_lower (h : Coupling μ ν n) (hc : Continuous p)
    (hs : HasCompactSupport p) (hp : ∀ x, 0 ≤ p x)
    (hm : μ ≤ volume.withDensity (fun x => ENNReal.ofReal (p x))) :
    eps n ≤ ∫ z, joint p z := by
  have he := h.envelope hc.measurable.ennreal_ofReal hm
  have hν := he Set.univ
  have hi : Integrable (joint p) := (joint_continuous hc).integrable_of_hasCompactSupport
    (joint_support hs hp)
  rw [Measure.map_apply measurable_omit4 MeasurableSet.univ, Set.preimage_univ,
    envelope_eq hp,← Measure.volume_eq_prod,← Measure.volume_eq_prod,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (joint_nonneg hp))] at hν
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (joint_nonneg hp))).mp (h.mass.trans hν)

lemma joint_scale (p : E d → ℝ) (z : Three (E d)) :
    joint (fun x => p x / 4) z = joint p z / 64 := by
  have h (x y z : ℝ) : x/4 * (y/4) * (z/4) = (x*y*z)/64 := by ring
  simp only [joint,dens,triple,h,min_div_div_right (by norm_num : (0:ℝ) ≤ 64)]

theorem Coupling.continuous_model (h : Coupling μ ν n) (ha : μ ≪ volume) :
    ∃ p : E d → ℝ, Continuous p ∧ HasCompactSupport p ∧ (∀ x, 0 ≤ p x) ∧
      (∫ x, p x) ≤ 1 ∧ eps (n+7) ≤ ∫ x, ∫ y, ∫ z, dens p x y z := by
  obtain ⟨S,p,hS,hb,hc,hs,hp,hi,hm⟩ := Approx.majorant h.total ha n
  have hlo := (h.restrict hS hb).joint_lower hc hs hp hm
  let q := fun x => p x / 4
  have hc' : Continuous q := hc.div_const 4
  have hs' : HasCompactSupport q := by
    apply HasCompactSupport.of_support_subset_isCompact hs.isCompact
    intro x hx
    apply subset_tsupport p
    change p x ≠ 0
    exact fun he => hx (show p x / 4 = 0 by rw [he,zero_div])
  have hp' (x) : 0 ≤ q x := div_nonneg (hp x) (by norm_num)
  refine ⟨q,hc',hs',hp',?_,?_⟩
  · rw [show (∫ x, q x) = _ from integral_div 4 p]
    linarith
  · rw [← joint_integral hc' hs' hp']
    unfold q
    simp only [joint_scale,integral_div]
    apply le_trans _ (div_le_div_of_nonneg_right hlo (by norm_num : (0:ℝ) ≤ 64))
    rw [eps,eps,show n+7=n+1+6 by omega,pow_add _ (n+1) 6,div_div]
    norm_num

/-- Additive couplings on Euclidean space force logarithmic dimension
for every absolutely continuous base law of mass at most one. -/
theorem ac_rank : ∃ C : ℕ, ∀ {d n : ℕ}, 2 ≤ n →
    ∀ (μ : Measure (E d)) (ν : Measure (Four (E d))), μ ≪ volume →
      Coupling μ ν n → d ≤ C*n := by
  obtain ⟨C,hC⟩ := euclidean
  refine ⟨C*5,?_⟩
  intro d n hn μ ν ha h
  obtain ⟨p,hc,hs,hp,hi,hlo⟩ := h.continuous_model ha
  apply (hC (by omega : 2 ≤ n+7) p hc hs hp hi hlo).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms Coupling.continuous_model
#print axioms ac_rank

end Cyclic.Sharp.Euclid
end
