import SharpPartnersCut

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {G : Type} [MeasurableSpace G] {m : Measure G} {p : G → ℝ} {D : Set G}

lemma Base.indicator (hp : Base m p) (hD : MeasurableSet D) : Base m (D.indicator p) := by
  refine ⟨hp.meas.indicator hD,fun x => Set.indicator_nonneg (fun x _ => hp.nn x) x,
    hp.integrable.indicator hD,?_⟩
  rw [integral_indicator hD]
  exact (setIntegral_le_integral hp.integrable (ae_of_all _ hp.nn)).trans hp.subprob

lemma density_indicator (hD : MeasurableSet D) (m : Measure G) (p : G → ℝ) :
    density m (D.indicator p) = (density m p).restrict D := by
  have h : (fun x => ENNReal.ofReal (D.indicator p x)) = D.indicator
      (fun x => ENNReal.ofReal (p x)) := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [density,h,withDensity_indicator hD,density,restrict_withDensity hD]

lemma retained_density (hp : Base m p) (hD : MeasurableSet D) {A : Set G} (ha : MeasurableSet A)
    {r : ℝ} (h : ENNReal.ofReal r ≤ density m (D.indicator p) A) :
    r ≤ ∫ x in A ∩ D, p x ∂m := by
  rw [density_indicator hD,Measure.restrict_apply ha,density,
    withDensity_apply _ (ha.inter hD),← ofReal_integral_eq_lintegral_ofReal
      hp.integrable.integrableOn (ae_of_all _ hp.nn)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp.nn)).mp h

variable [AddCommGroup G] {I : Param G → ℂ}

def Hereditary (m : Measure G) (p : G → ℝ) (I : Param G → ℂ) : Prop :=
  ∀ S : Set G, MeasurableSet S → (signed m I S)^16 ≤
    ∫ z, bound (S.indicator p) z ∂law m

def captureCost : ℕ := 64 * (16*131)

variable [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSingletonClass G]
  [SFinite m] [m.IsAddLeftInvariant] {n : ℕ}

/-- Repeat the star construction on the centre slice itself, so that
rank capture cannot be spent on points outside that slice. -/
theorem second_coupling (hn : 2 ≤ n) (hp : Base m p)
    (hI : Measurable I) (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z)
    (he : eps n ≤ (∫ z, I z ∂law m).re) (hh : Hereditary m p I)
    (R : G → G → Prop)
    (hedge : ∀ᵐ z ∂law m, ¬R z.1 (z.1+z.2.1) → ‖I z‖ ≤ eps (4*n)*bound p z) :
    ∃ (η : G) (D : Set G) (ν : Measure (Four G)), MeasurableSet D ∧
      D ⊆ good m p I n ∧ (∀ x ∈ D, R x η) ∧
      Coupling (density m (D.indicator p)) ν (captureCost*n) ∧
      ∀ S ⊆ D, MeasurableSet S → eps (n+1)*(∫ x in S, p x ∂m) ≤ signed m I S := by
  obtain ⟨η,D,hD,hgood,hpos,hR,hlow⟩ := centre hn hp hI hb he R hedge
  have h₁ : eps (131*n) ≤ signed m I D := by
    apply le_trans _ (hlow D (Set.Subset.refl _) hD)
    apply le_trans _ (mul_le_mul_of_nonneg_left hpos (eps_nonneg (n+1)))
    rw [← eps_product]
    exact antitone_eps (by omega)
  have h₂ := (pow_le_pow_left₀ (eps_nonneg _) h₁ 16).trans (hh D hD)
  rw [← eps_multiple,show 131*n*16=16*131*n by ring] at h₂
  have ht := hp.indicator hD
  obtain ⟨ν,hν,_⟩ := coupling_le ht ht.bound_ok (by omega) h₂
  rw [← mul_assoc] at hν
  exact ⟨η,D,ν,hD,hgood,hR,hν,hlow⟩

#print axioms second_coupling

end Cyclic.Sharp.Star
end
