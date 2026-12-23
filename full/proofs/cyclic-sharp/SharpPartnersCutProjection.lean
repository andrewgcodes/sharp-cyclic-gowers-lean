import SharpPartnersCutEvent

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Keep the first-coordinate fibres with positive measure. This avoids
any measurability assumption on a relation implied by the full event. -/
theorem positive_fibres (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) :
    ∃ U : Set X, MeasurableSet U ∧ (∀ x ∈ U, ∃ y, (x,y) ∈ S) ∧
      (μ.prod ν) (S \ (Prod.fst ⁻¹' U)) = 0 := by
  let U := {x | ν (Prod.mk x ⁻¹' S) ≠ 0}
  have hU : MeasurableSet U := (measurable_measure_prodMk_left (ν := ν) hs
    (measurableSet_singleton 0)).compl
  refine ⟨U,hU,?_,?_⟩
  · intro x hx
    by_contra! h
    have h₀ : Prod.mk x ⁻¹' S = (∅ : Set Y) := Set.eq_empty_of_forall_notMem h
    apply hx
    rw [h₀,measure_empty]
  · rw [Measure.prod_apply (hs.diff (measurable_fst hU))]
    have h (x : X) : ν (Prod.mk x ⁻¹' (S \ Prod.fst ⁻¹' U)) = 0 := by
      by_cases hx : x ∈ U
      · have he : Prod.mk x ⁻¹' (S \ Prod.fst ⁻¹' U) = ∅ := by ext y; simp [hx]
        rw [he,measure_empty]
      · have he : ν (Prod.mk x ⁻¹' S) = 0 := not_ne_iff.mp hx
        exact measure_mono_null (fun _ h => h.1) he
    simp only [h,lintegral_zero]

end

variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] {p t : G → ℝ}
  {I : Param G → ℂ} {n : ℕ} {S D : Set G}


def edge (z : Param G) := (z.1,z.1+z.2.1)

lemma edge_positive {U : Set (Param G)} (m : Measure G) [SFinite m] (hu : MeasurableSet U) :
    ∃ Q : Set (G × G), MeasurableSet Q ∧ (∀ y ∈ Q, ∃ z ∈ U, edge z = y) ∧
      (law m) (U \ edge ⁻¹' Q) = 0 := by
  let e := @MeasurableEquiv.prodAssoc G G (Three G) _ _ _
  let m₃ := m.prod (m.prod m)
  have he : MeasurePreserving e ((m.prod m).prod m₃) (law m) :=
    measurePreserving_prodAssoc m m m₃
  obtain ⟨V,hV,hv,hn⟩ := positive_fibres (m.prod m) m₃ (he.measurable hu)
  let Q := (fun z : G × G => (z.1,z.2-z.1)) ⁻¹' V
  have hQ : MeasurableSet Q := (show Measurable (fun z : G × G => (z.1,z.2-z.1)) by
    fun_prop) hV
  refine ⟨Q,hQ,?_,?_⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨u,hu⟩ := hv (x,y-x) h
    exact ⟨e ((x,y-x),u),hu,Prod.ext rfl (add_sub_cancel _ _)⟩
  · have hm : Measurable (edge (G:=G)) := by unfold edge; fun_prop
    rw [← he.map_eq,Measure.map_apply he.measurable (hu.diff (hm hQ))]
    apply measure_mono_null _ hn
    rintro ⟨⟨x,y⟩,z⟩ ⟨h,h'⟩
    refine ⟨h,?_⟩
    change (x,y) ∉ V
    change (x,x+y-x) ∉ V at h'
    rwa [add_sub_cancel_left] at h'

omit [m.IsAddLeftInvariant] in
theorem edge_support (hp : Base m p) (hI : Measurable I) (R : G → G → Prop)
    (hedge : ∀ᵐ z ∂law m, ¬R z.1 (z.1+z.2.1) → ‖I z‖ ≤ eps (4*n)*bound p z) :
    ∃ Q : Set (G × G), MeasurableSet Q ∧
      (∀ y ∈ Q, y.1 ∈ good m p I n ∧ R y.1 y.2) ∧
      ∀ᵐ z ∂density (law m) (active m p I n), edge z ∈ Q := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hedge)
  obtain ⟨Q,hQ,hq,hz⟩ := edge_positive m ((measurable_event hp hI n).diff hm)
  refine ⟨Q,hQ,?_,?_⟩
  · intro y hy
    obtain ⟨z,⟨⟨hg,ht⟩,hn⟩,rfl⟩ := hq y hy
    refine ⟨hg,?_⟩
    by_contra h
    exact hn (hN (fun h' => (not_le.mpr ht) (h' h)))
  · have h₁ : ∀ᵐ z ∂law m, z ∉ N := by simpa [ae_iff] using hn
    have h₂ : ∀ᵐ z ∂law m, z ∉ (event m p I n \ N) \ edge ⁻¹' Q :=
      by rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using hz
    rw [density,active,ae_withDensity_iff ((hI.norm.indicator (measurable_event hp hI n)).ennreal_ofReal)]
    filter_upwards [h₁,h₂] with z hn hz
    intro h
    have he : z ∈ event m p I n := by
      by_contra h'
      exact h (by rw [Set.indicator_of_notMem h',ENNReal.ofReal_zero])
    exact by_contra (fun hu => hz ⟨⟨he,hn⟩,hu⟩)

#print axioms edge_support

end Cyclic.Sharp.Star
end
