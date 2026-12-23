import SharpShortSelectDefs

/-! Measurable selection in a countable family. First restrict to
finitely many indices, then choose a witness measurably on their union. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory Finset
open scoped Classical ENNReal
set_option autoImplicit false
variable {X I : Type} [MeasurableSpace X] [MeasurableSpace I] [Nonempty I]
    {A : I → Set X}

lemma choose_finite (h : ∀ i, MeasurableSet (A i)) (L : Finset I) :
    ∃ f : X → I, Measurable f ∧ (Set.range f).Finite ∧
      ∀ x ∈ ⋃ i ∈ L, A i, x ∈ A (f x) := by
  induction L using Finset.induction_on with
  | empty =>
    let i := Classical.arbitrary I
    refine ⟨fun _ => i,measurable_const,(Set.finite_singleton i).subset ?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact Set.mem_singleton _
    · simp
  | @insert i L _ ih =>
    obtain ⟨f,hf,hr,hw⟩ := ih
    let g := fun x => if x ∈ A i then i else f x
    refine ⟨g,Measurable.ite (h i) measurable_const hf,(hr.insert i).subset ?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      unfold g
      split
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self _)
    · intro x hx
      rw [Finset.set_biUnion_insert] at hx
      unfold g
      split
      next hi => exact hi
      next hi => exact hw x (hx.resolve_left hi)

theorem choose_popular [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (h : ∀ i, MeasurableSet (A i)) {δ : ℝ} (hp : 0 ≤ δ)
    (hb : δ < μ.real (⋃ i, A i)) :
    ∃ (E : Set X) (f : X → I), MeasurableSet E ∧ Measurable f ∧ (Set.range f).Finite ∧
      δ ≤ μ.real E ∧ ∀ x ∈ E, x ∈ A (f x) := by
  let B := fun L : Finset I => ⋃ i ∈ L, A i
  have hm : Monotone B := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have hu : (⋃ L, B L) = ⋃ i, A i := by
    ext x
    simp only [B,Set.mem_iUnion,exists_prop]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨{i},i,mem_singleton_self _,hi⟩⟩
  have ht := hm.measure_iUnion (μ := μ)
  rw [hu] at ht
  have hb' := (ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top μ _)).mpr hb
  rw [ht,lt_iSup_iff] at hb'
  obtain ⟨L,hL⟩ := hb'
  obtain ⟨f,hf,hr,hw⟩ := choose_finite h L
  exact ⟨B L,f,MeasurableSet.biUnion L.countable_toSet (fun i _ => h i),hf,hr,
    ((ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top μ _)).mp hL).le,hw⟩

#print axioms choose_popular
end Cyclic.Sharp.Fibre
end
