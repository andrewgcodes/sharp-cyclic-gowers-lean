import SharpPartnersStarHolder

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {X Y G : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]

lemma prod_mass {α : Measure X} {β : Measure Y} [SFinite β]
    (h : α Set.univ ≤ 1) (k : β Set.univ ≤ 1) : (α.prod β) Set.univ ≤ 1 := by
  rw [← Set.univ_prod_univ,Measure.prod_prod]
  exact mul_le_one₀ h (by positivity) k

lemma fst_cap (α : Measure X) {β : Measure Y} [SFinite β] (h : β Set.univ ≤ 1) :
    (α.prod β).map Prod.fst ≤ α := by
  rw [Measure.map_fst_prod]
  exact Measure.le_iff.mpr fun _ _ => mul_le_of_le_one_left (by positivity) h

lemma tail_cap {α : Measure X} {β : Measure Y} [SFinite β] {μ : Measure G}
    {f : Y → G} (hf : Measurable f) (h : α Set.univ ≤ 1) (hβ : β.map f ≤ μ) :
    (α.prod β).map (f ∘ Prod.snd) ≤ μ := by
  rw [← Measure.map_map hf measurable_snd]
  apply le_trans _ hβ
  apply Measure.map_mono _ hf
  rw [Measure.map_snd_prod]
  exact Measure.le_iff.mpr fun _ _ => mul_le_of_le_one_left (by positivity) h

variable [AddCommGroup G] {μ : Measure G}

/-- The centre and each of its four neighbours contribute a separate
power of the base mass in the Hölder bound. -/
lemma incident_slot [SFinite μ] (hm : μ Set.univ ≤ 1) {j : Vertex} (hj : j ∈ incident) :
    ∃ f : Param G → G, Measurable f ∧ (∀ z, f (coords j z) = z.1) ∧ (law μ).map f ≤ μ := by
  have h₂ := prod_mass hm hm
  have h₃ := prod_mass hm h₂
  have h₄ := prod_mass hm h₃
  simp only [incident,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl
  · exact ⟨Prod.fst,measurable_fst,by intro; simp [coords,point],fst_cap μ h₄⟩
  · exact ⟨_,measurable_fst.comp measurable_snd,by intro; simp [coords,point],
      tail_cap measurable_fst hm (fst_cap μ h₃)⟩
  · exact ⟨_,by fun_prop,by intro; simp [coords,point],
      tail_cap (measurable_fst.comp measurable_snd) hm (tail_cap measurable_fst hm (fst_cap μ h₂))⟩
  · exact ⟨_,by fun_prop,by intro; simp [coords,point],
      tail_cap ((measurable_fst.comp measurable_snd).comp measurable_snd) hm
        (tail_cap (measurable_fst.comp measurable_snd) hm
          (tail_cap measurable_fst hm (fst_cap μ hm)))⟩
  · have h₀ : μ.map id ≤ μ := Measure.map_id.le
    exact ⟨_,by fun_prop,by intro; simp [coords,point],
      tail_cap (((measurable_id.comp measurable_snd).comp measurable_snd).comp measurable_snd) hm
        (tail_cap ((measurable_id.comp measurable_snd).comp measurable_snd) hm
          (tail_cap (measurable_id.comp measurable_snd) hm (tail_cap measurable_id hm h₀)))⟩

variable [MeasurableAdd₂ G] [MeasurableNeg G] {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]
  {p : G → ℝ} {I : Param G → ℝ}

lemma slot_mass (hp : Base m p) {S : Set G} (hs : MeasurableSet S)
    {j : Vertex} (hj : j ∈ incident) :
    density (law m) (w p j) (Prod.fst ⁻¹' S) ≤ density m p S := by
  let _ := hp.finite
  obtain ⟨f,hf,he,hm⟩ := incident_slot hp.mass hj
  have h := hm S
  rw [← star_law hp.meas hp.nn j,Measure.map_map hf (measurable_coords _),
    show f ∘ coords j = Prod.fst from funext he,Measure.map_apply measurable_fst hs] at h
  exact h

theorem deletion_measure (hp : Base m p) (hi : Admissible m p I)
    {S : Set G} (hs : MeasurableSet S) :
    density (law m) I (Prod.fst ⁻¹' S) ≤ (density m p S) ^ (5/16:ℝ) := by
  apply (holder hp hi _ (measurable_fst hs)).trans
  have h (j : Vertex) (_ : j ∈ univ) : density (law m) (w p j) (Prod.fst ⁻¹' S) ≤
      if j ∈ incident then density m p S else 1 := by
    split
    · next hj => exact slot_mass hp hs hj
    · exact (measure_mono (Set.subset_univ _)).trans (star_total hp j)
  have hu := prod_le_prod' h
  rw [prod_ite_mem,univ_inter,prod_const,card_incident] at hu
  exact (ENNReal.rpow_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq (by
    rw [← ENNReal.rpow_natCast_mul]; norm_num)

theorem deletion (hp : Base m p) (hi : Admissible m p I)
    {S : Set G} (hs : MeasurableSet S) :
    (∫ z in Prod.fst ⁻¹' S, I z ∂law m) ≤ (∫ x in S, p x ∂m) ^ (5/16:ℝ) := by
  have h := deletion_measure hp hi hs
  have hp' : 0 ≤ ∫ x in S, p x ∂m := integral_nonneg hp.nn
  rw [density,density,withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable.integrableOn (ae_of_all _ hp.nn),
    ← ofReal_integral_eq_lintegral_ofReal (integral_le_one hp hi).1.integrableOn
      (ae_restrict_of_ae hi.nn),ENNReal.ofReal_rpow_of_nonneg hp' (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hp' _)).mp h

#print axioms deletion

end Cyclic.Sharp.Star
end
