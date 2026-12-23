import SharpObstructionClockDefs

noncomputable section
namespace Cyclic.Sharp.Obstruction.Joining
open Coord Balance MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

namespace Cancellation

variable {X T : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {F : X → ℂ} {κ : X → T} {ε : ℝ}

/-- Restrict an approximate sign reversal to any invariant piece. -/
lemma piece {U : X → X} (hm : MeasurePreserving U μ μ) (hi : Integrable F μ)
    (hj : Integrable (F ∘ U) μ) {S : Set X} (hs : MeasurableSet S) (hinv : U ⁻¹' S = S)
    (he : ∀ x ∈ S, ‖F x + F (U x)‖ ≤ ε) :
    2 * ‖∫ x in S, F x ∂μ‖ ≤ ε * μ.real S := by
  have hmap := setIntegral_map (μ := μ) hs
    (show AEStronglyMeasurable F (μ.map U) by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
    hm.measurable.aemeasurable
  rw [hm.map_eq,hinv] at hmap
  have hb := norm_setIntegral_le_of_norm_le_const (f := fun x => F x + F (U x))
    (measure_lt_top μ S) he
  rw [integral_add hi.integrableOn (show IntegrableOn (fun x => F (U x)) S μ from hj.integrableOn),
    ← hmap,← two_mul,norm_mul,Complex.norm_ofNat] at hb
  exact hb

/-- The pieces are assigned on the clock, so every translation preserves
each piece. Induction subtracts previously used sets to avoid overcounting. -/
lemma cover (hi : Integrable F μ) (O : T → Set T) (ho : ∀ t, MeasurableSet (κ ⁻¹' O t))
    (U : T → X → X) (hm : ∀ t, MeasurePreserving (U t) μ μ)
    (hj : ∀ t, Integrable (F ∘ U t) μ) (hk : ∀ t x, κ (U t x) = κ x)
    (he : ∀ t x, κ x ∈ O t → ‖F x + F (U t x)‖ ≤ ε)
    (A : Finset T) (S : Set T) (hs : MeasurableSet (κ ⁻¹' S))
    (hc : ∀ x, κ x ∈ S → κ x ∈ ⋃ t ∈ A, O t) :
    2 * ‖∫ x in κ ⁻¹' S, F x ∂μ‖ ≤ ε * μ.real (κ ⁻¹' S) := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    have hempty : κ ⁻¹' S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simpa using hc x hx
    simp [hempty]
  | @insert t A _ ih =>
    have hfirst : MeasurableSet (κ ⁻¹' (S ∩ O t)) := hs.inter (ho t)
    have hrest : MeasurableSet (κ ⁻¹' (S \ O t)) := hs.diff (ho t)
    have hA : ∀ x, κ x ∈ S \ O t → κ x ∈ ⋃ u ∈ A, O u := by
      intro x hx
      obtain ⟨u,hu,hux⟩ := Set.mem_iUnion₂.mp (hc x hx.1)
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact (hx.2 hux).elim
      exact Set.mem_iUnion₂.mpr ⟨u,hu,hux⟩
    have hdis : Disjoint (κ ⁻¹' (S ∩ O t)) (κ ⁻¹' (S \ O t)) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
    have hinv : U t ⁻¹' (κ ⁻¹' (S ∩ O t)) = κ ⁻¹' (S ∩ O t) := by
      ext x
      simp only [Set.mem_preimage,hk]
    have hb := piece (hm t) hi (hj t) hfirst hinv (fun x hx => he t x hx.2)
    have hu : κ ⁻¹' S = κ ⁻¹' (S ∩ O t) ∪ κ ⁻¹' (S \ O t) := by
      rw [← Set.preimage_union,Set.inter_union_sdiff]
    rw [hu,setIntegral_union hdis hrest hi.integrableOn hi.integrableOn,
      measureReal_union hdis hrest,mul_add]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [mul_add]; exact add_le_add hb (ih _ hrest hA))

end Cancellation

/-- Fibrewise cancellation on a compact space requires no measurable
choice of a transformation as a function of the clock. -/
theorem compact_cancel {X T : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace T] [T2Space T]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℂ} {κ : X → T}
    (hF : Continuous F) (hκ : Continuous κ)
    (h : ∀ t : T, ∃ U : X → X, Continuous U ∧ MeasurePreserving U μ μ ∧
      (∀ x, κ (U x) = κ x) ∧ ∀ x, κ x = t → F (U x) = -F x) :
    (∫ x, F x ∂μ) = 0 := by
  choose U hu hm hk hf using h
  have hi := hF.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hj (t) : Integrable (F ∘ U t) μ :=
    (hF.comp (hu t)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let O := fun t => (κ '' {x | ε ≤ ‖F x + F (U t x)‖})ᶜ
  have ho (t) : IsOpen (O t) := by
    have hc : IsClosed {x | ε ≤ ‖F x + F (U t x)‖} :=
      isClosed_le continuous_const (hF.add (hF.comp (hu t))).norm
    exact (hc.isCompact.image hκ).isClosed.isOpen_compl
  have he (t x) (hx : κ x ∈ O t) : ‖F x + F (U t x)‖ ≤ ε :=
    le_of_not_gt fun hlt => hx ⟨x,hlt.le,rfl⟩
  have ht (t : T) : t ∈ O t := by
    rintro ⟨x,hx,rfl⟩
    change ε ≤ ‖F x + F (U (κ x) x)‖ at hx
    rw [hf _ x rfl,add_neg_cancel,norm_zero] at hx
    exact hε.not_ge hx
  obtain ⟨A,hA⟩ := (isCompact_range hκ).elim_finite_subcover O ho
    (fun t _ => Set.mem_iUnion.mpr ⟨t,ht t⟩)
  have hb := Cancellation.cover hi O (fun t => ((ho t).preimage hκ).measurableSet)
    U hm hj hk he A Set.univ (by simp) (fun x _ => hA (Set.mem_range_self x))
  simp only [Set.preimage_univ,Measure.restrict_univ,Measure.real_def,measure_univ,
    ENNReal.toReal_one,mul_one] at hb
  linarith

#print axioms compact_cancel

end Cyclic.Sharp.Obstruction.Joining
end
