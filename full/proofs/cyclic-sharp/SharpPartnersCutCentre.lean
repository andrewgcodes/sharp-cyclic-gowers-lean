import SharpPartnersCutProjection

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

def pair {G : Type} (z : Four G) := (z.1,z.2.1)

@[fun_prop] lemma pair_measurable {G : Type} [MeasurableSpace G] :
    Measurable (pair (G:=G)) := by unfold pair; fun_prop

theorem pair_bound {G : Type} [AddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {ν : Measure (Four G)} {n : ℕ} (h : Coupling μ ν n) :
    ν.map pair ≤ μ.prod μ := by
  let _ := h.finite
  let e := (@MeasurableEquiv.prodAssoc G G G _ _ _).symm
  have he : MeasurePreserving e (μ.prod (μ.prod μ)) ((μ.prod μ).prod μ) :=
    (measurePreserving_prodAssoc μ μ μ).symm MeasurableEquiv.prodAssoc
  have h₁ := (Measure.map_mono h.marginal4 he.measurable).trans_eq he.map_eq
  have h₂ := (Measure.map_mono h₁ measurable_fst).trans (fst_cap _ h.total)
  rw [Measure.map_map he.measurable Euclid.measurable_omit4,Measure.map_map measurable_fst
    (he.measurable.comp Euclid.measurable_omit4)] at h₂
  exact h₂

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] {p t : G → ℝ}
  {I : Param G → ℂ} {n : ℕ} {S D : Set G}

variable [MeasurableSingletonClass G]

theorem cut_coupling (hn : 2 ≤ n) (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) (he : eps n ≤ (∫ z, I z ∂law m).re)
    (R : G → G → Prop)
    (hedge : ∀ᵐ z ∂law m, ¬R z.1 (z.1+z.2.1) → ‖I z‖ ≤ eps (4*n)*bound p z) :
    ∃ (ν : Measure (Four G)) (Q : Set (G × G)), Coupling (density m p) ν (64*(n+2)) ∧
      MeasurableSet Q ∧ (∀ y ∈ Q, y.1 ∈ good m p I n ∧ R y.1 y.2) ∧
      (∀ᵐ y ∂ν.map pair, y ∈ Q) ∧ ν ≤ (density (law m) (active m p I n)).map face := by
  obtain ⟨ν,hν,hdom⟩ := coupling_le hp (active_ok hp hI hb n) (by omega : 2 ≤ n+2)
    (active_mass hn hp hI hb he)
  obtain ⟨Q,hQ,hq,ha⟩ := edge_support hp hI R hedge
  refine ⟨ν,Q,hν,hQ,hq,?_,hdom⟩
  have hh := Measure.absolutelyContinuous_of_le (Measure.map_mono hdom pair_measurable)
  apply hh.ae_le
  rw [Measure.map_map pair_measurable measurable_face]
  exact (ae_map_iff (pair_measurable.comp measurable_face).aemeasurable
    (p := fun x => x ∈ Q) hQ).mpr ha

/-- The centre may be chosen even when R itself is not measurable.
The output is a measurable slice of the positive-fibre relation. -/
theorem centre (hn : 2 ≤ n) (hp : Base m p) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound p z) (he : eps n ≤ (∫ z, I z ∂law m).re)
    (R : G → G → Prop)
    (hedge : ∀ᵐ z ∂law m, ¬R z.1 (z.1+z.2.1) → ‖I z‖ ≤ eps (4*n)*bound p z) :
    ∃ (η : G) (D : Set G), MeasurableSet D ∧ D ⊆ good m p I n ∧
      eps (129*n) ≤ ∫ x in D, p x ∂m ∧ (∀ x ∈ D, R x η) ∧
      ∀ S ⊆ D, MeasurableSet S → eps (n+1)*(∫ x in S, p x ∂m) ≤ signed m I S := by
  obtain ⟨ν,Q,hν,hQ,hq,hs,_⟩ := cut_coupling hn hp hI hb he R hedge
  have hm : ENNReal.ofReal (eps (64*(n+2))) ≤ ν.map pair Set.univ := by
    rw [Measure.map_apply pair_measurable MeasurableSet.univ,Set.preimage_univ]
    exact hν.mass
  obtain ⟨η,hη⟩ := Euclid.pair_centre (fun x y => (x,y) ∈ Q) hp.mass hm (pair_bound hν) hs
  let D := {x | (x,η) ∈ Q}
  have hd : MeasurableSet D := (measurable_id.prodMk measurable_const) hQ
  have hsub : D ⊆ good m p I n := fun _ hx => (hq _ hx).1
  refine ⟨η,D,hd,hsub,?_,fun _ hx => (hq _ hx).2,?_⟩
  · have h' := antitone_eps (by omega : 64*(n+2)+1 ≤ 129*n)
    have h₂ : eps (64*(n+2)+1) = eps (64*(n+2)) / 2 := by
      rw [eps,eps,pow_succ,div_div]
    rw [h₂] at h'
    apply h'.trans
    rw [density,withDensity_apply _ hd,← ofReal_integral_eq_lintegral_ofReal
      hp.integrable.integrableOn (ae_of_all _ hp.nn)] at hη
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp.nn)).mp hη
  · intro S hS hmeas
    exact signed_lower hp (signed_integrable hp hI hb) (fun _ hx => (hsub (hS hx)).2) hmeas

#print axioms pair_bound
#print axioms cut_coupling
#print axioms centre

end Cyclic.Sharp.Star
end
