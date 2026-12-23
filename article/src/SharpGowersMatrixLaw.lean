import SharpGowersMatrixDensity

/-! The law of the four vertices. Every projection onto three vertices
is dominated by the product law, by dropping the remaining weight. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Cyclic.Sharp.MatrixCoeff
open Euclid
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] {m μ : Measure X} {w : X → ℝ}

def threeLaw (μ : Measure X) := μ.prod (μ.prod μ)
def density3 (w : X → ℝ) (z : Three X) :=
  ENNReal.ofReal (w z.1) * (ENNReal.ofReal (w z.2.1) * ENNReal.ofReal (w z.2.2))

theorem push_bound {Y : Type} [MeasurableSpace Y] {π : Y → X}
    {η : Measure Y} (hπ : MeasurePreserving π η m) {f : Y → ℝ≥0∞} {g : X → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ y, f y ≤ g (π y)) :
    (η.withDensity f).map π ≤ m.withDensity g := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hπ.measurable hs, withDensity_apply _ (hπ.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (hπ.measurable hs),
    ← hπ.lintegral_comp (hg.indicator hs)]
  apply lintegral_mono
  intro y
  by_cases hy : π y ∈ s
  · simpa [hy] using h y
  · simp [hy]

theorem density3_measurable (hw : Measurable w) : Measurable (density3 w) := by
  unfold density3
  fun_prop

theorem law_product [SFinite m] (hw : Measurable w) :
    threeLaw (law m w) = (threeLaw m).withDensity (density3 w) := by
  unfold threeLaw law
  rw [prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal,
    prod_withDensity hw.ennreal_ofReal (by fun_prop)]
  rfl

variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X]

def fourLaw (m : Measure X) (w : X → ℝ) :=
  (law (threeLaw (law m w)) (fourth w)).map complete4

theorem four_mass (hw : Measurable w) (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x)
    (h1 : ∀ x, w x ≤ 1) (hm : (∫ x, w x ∂m) ≤ 1) :
    fourLaw m w Set.univ =
      ENNReal.ofReal (∫ q, fourth w q ∂(law m w).prod ((law m w).prod (law m w))) := by
  let _ := finite_of_subprob (law_subprob hi h0 hm)
  rw [fourLaw,Measure.map_apply complete4_measurable MeasurableSet.univ, Set.preimage_univ]
  exact law_mass (fourth_int hw h0 h1) (fun _ => h0 _)

theorem four_supported [MeasurableSingletonClass X] :
    ∀ᵐ z ∂fourLaw m w, z.1 - z.2.1 - z.2.2.1 + z.2.2.2 = 0 := by
  rw [fourLaw,ae_map_iff complete4_measurable.aemeasurable]
  · apply Eventually.of_forall
    intro q
    simp only [complete4]
    abel
  · exact (show Measurable (fun z : Four X => z.1 - z.2.1 - z.2.2.1 + z.2.2.2)
      by fun_prop) (measurableSet_singleton 0)

theorem marginal [SFinite m] (hw : Measurable w) (h1 : ∀ x, w x ≤ 1)
    (π : Four X → Three X) (hπ : Measurable π)
    (hp : MeasurePreserving (π ∘ complete4) (threeLaw m) (threeLaw m))
    (q : Three X → X)
    (he : ∀ z, density3 w z * ENNReal.ofReal (fourth w z) =
      ENNReal.ofReal (w (q z)) * density3 w (π (complete4 z))) :
    (fourLaw m w).map π ≤ threeLaw (law m w) := by
  rw [fourLaw,Measure.map_map hπ complete4_measurable,law_product hw]
  unfold law
  rw [← withDensity_mul _ (density3_measurable hw) (by unfold fourth; fun_prop)]
  apply push_bound hp (density3_measurable hw)
  intro z
  rw [Pi.mul_apply,he]
  exact mul_le_of_le_one_left (by exact bot_le) (ENNReal.ofReal_le_one.mpr (h1 _))

theorem couple_of_mass [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant]
    [MeasurableSingletonClass X] (hw : Measurable w) (hi : Integrable w m)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) (hm : (∫ x, w x ∂m) ≤ 1) {n : ℕ}
    (hmass : eps n ≤ ∫ q, fourth w q ∂(law m w).prod ((law m w).prod (law m w))) :
    Coupling (law m w) (fourLaw m w) n := by
  refine ⟨law_subprob hi h0 hm,?_,four_supported,?_,?_,?_,?_⟩
  · rw [four_mass hw hi h0 h1 hm]
    exact ENNReal.ofReal_le_ofReal hmass
  · refine marginal hw h1 omit1 (by unfold omit1; fun_prop) (omit1_preserving m)
      (fun z => z.1) (fun z => ?_)
    simp only [density3,fourth,omit1,complete4]
    ac_rfl
  · refine marginal hw h1 omit2 (by unfold omit2; fun_prop) (omit2_preserving m)
      (fun z => z.2.1) (fun z => ?_)
    simp only [density3,fourth,omit2,complete4]
    ac_rfl
  · refine marginal hw h1 omit3 (by unfold omit3; fun_prop) (omit3_preserving m)
      (fun z => z.2.2) (fun z => ?_)
    simp only [density3,fourth,omit3,complete4]
    ac_rfl
  · refine marginal hw h1 omit4 (by unfold omit4; fun_prop) (omit4_preserving m)
      (fun z => z.2.1+z.2.2-z.1) (fun z => ?_)
    simp only [density3,fourth,omit4,complete4]
    ac_rfl

#print axioms couple_of_mass
end Cyclic.Sharp.MatrixCoeff
