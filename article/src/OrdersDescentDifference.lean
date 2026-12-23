import OrdersDescentParameter

/-! A signed average is represented by a shared parameter with one
additional Boolean coordinate. The same displacement therefore tests the
untranslated and the averaged pair. -/
noncomputable section
namespace Cyclic.Orders.Nil.FaceLaw
open MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {I Y Z L : Type} [TopologicalSpace I] [TopologicalSpace Y]

def tag (b : Bool) (u : I) (A : I → Y → ℂ) (p : Bool × I) (y : Y) : ℂ :=
  if p.1 then A u y else if b then - A p.2 y else A p.2 y

lemma tag_cont (b : Bool) (u : I) {A : I → Y → ℂ} (hA : Continuous (Function.uncurry A)) :
    Continuous (Function.uncurry (tag b u A)) := by
  let g := fun q : Bool × I × Y => tag b u A (q.1,q.2.1) q.2.2
  have hg : Continuous g := by
    rw [continuous_prod_of_discrete_left]
    intro c
    cases c
    · cases b
      · exact hA
      · exact hA.neg
    · exact hA.comp (continuous_const.prodMk continuous_snd)
  exact hg.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

variable [MeasurableSpace I] [CompactSpace I] [T2Space I] [SecondCountableTopology I]
  [BorelSpace I] (ν : Measure I) [IsProbabilityMeasure ν]

lemma difference_integral [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    [CompactSpace Z] [SecondCountableTopology Z] (m : Measure Z) [IsFiniteMeasure m]
    (u : I) {A B : I → Y → ℂ} (ha : Continuous (Function.uncurry A))
    (hb : Continuous (Function.uncurry B)) {f g : Z → Y} (hf : Continuous f) (hg : Continuous g) :
    (∫ p, ∫ x, tag true u A p (f x) * conj (tag false u B p (g x)) ∂m
      ∂(Measure.count.prod ν)) =
    (∫ x, A u (f x) * conj (B u (g x)) ∂m) -
      ∫ i, ∫ x, A i (f x) * conj (B i (g x)) ∂m ∂ν := by
  let C := fun p : (Bool × I) × Z =>
    tag true u A p.1 (f p.2) * conj (tag false u B p.1 (g p.2))
  have hc : Continuous C :=
    ((tag_cont true u ha).comp (continuous_fst.prodMk (hf.comp continuous_snd))).mul
      (Complex.continuous_conj.comp
        ((tag_cont false u hb).comp (continuous_fst.prodMk (hg.comp continuous_snd))))
  have hi : Integrable C ((Measure.count.prod ν).prod m) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_prod _ hi.integral_prod_left, integral_count, Fintype.sum_bool]
  simp only [C, tag, if_true, Bool.false_eq_true, if_false, neg_mul, integral_neg,
    integral_const, probReal_univ, one_smul, sub_eq_add_neg]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [SecondCountableTopology L]
  {μ : Measure Y} {ρ : Measure (Y × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
  {R : L → Y → Y} (h : FaceLaw μ ρ R)

include h in
theorem fixed_difference (u : I) {A B : I → Y → ℂ}
    (ha : Continuous (Function.uncurry A)) (hb : Continuous (Function.uncurry B)) {δ : ℝ}
    (hl : ∀ l, ‖(∫ y, A u y * conj (B u (R l y)) ∂μ) -
        ∫ i, ∫ y, A i y * conj (B i (R l y)) ∂μ ∂ν‖ ≤ δ) :
    ‖(∫ p, A u p.1 * conj (B u p.2) ∂ρ) -
      ∫ i, ∫ p, A i p.1 * conj (B i p.2) ∂ρ ∂ν‖ ≤ δ := by
  rw [← difference_integral ν ρ u ha hb continuous_fst continuous_snd]
  refine (h.fixed_shared (Measure.count.prod ν) (tag_cont true u ha)
    (tag_cont false u hb)) fun l => ?_
  have hr : Continuous (R l) := h.cont.comp (continuous_const.prodMk continuous_id)
  rw [difference_integral ν μ u ha hb (f := fun y => y) continuous_id hr]
  exact hl _

#print axioms fixed_difference
end Cyclic.Orders.Nil.FaceLaw
end
