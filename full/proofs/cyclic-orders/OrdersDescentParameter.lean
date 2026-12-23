import OrdersGowersHaarFixed

/-! Fixed-displacement domination in the presence of a shared independent
parameter. Keeping this parameter inside the integral preserves the
cancellation between a test and its central average. -/
noncomputable section
namespace Cyclic.Orders.Nil.FaceLaw
open MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {Y L I : Type}
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] [Group L] [TopologicalSpace L]
  [TopologicalSpace I] [CompactSpace I] [T2Space I] [SecondCountableTopology I]
  [MeasurableSpace I] [BorelSpace I]
  {μ : Measure Y} {ρ : Measure (Y × Y)} [IsFiniteMeasure ρ]
  {R : L → Y → Y} (h : FaceLaw μ ρ R)
  (ν : Measure I) [IsFiniteMeasure ν]

def copyParam (p : I × Y × Y) : (I × Y) × I × Y := ((p.1,p.2.1),(p.1,p.2.2))

lemma copy_meas {I Y : Type} [MeasurableSpace I] [MeasurableSpace Y] : Measurable (copyParam (I := I) (Y := Y)) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd)

include h in
lemma shared :
    FaceLaw (ν.prod μ) ((ν.prod ρ).map copyParam) (fun l q => (q.1, R l q.2)) := by
  have hc (l : L) : Measurable (R l) :=
    (show Continuous (R l) from h.cont.comp (continuous_const.prodMk continuous_id)).measurable
  constructor
  · exact continuous_snd.fst.prodMk (h.cont.comp (continuous_fst.prodMk continuous_snd.snd))
  · intro l k y
    exact Prod.ext rfl (h.mul l k y.2)
  · refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst copy_meas]
    exact ((MeasurePreserving.id ν).prod h.fst).map_eq
  · refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd copy_meas]
    exact ((MeasurePreserving.id ν).prod h.snd).map_eq
  · intro l
    exact Model.equivariant_map copy_meas ((MeasurePreserving.id ν).prod (h.left l))
      ((measurable_fst.fst.prodMk ((hc l).comp measurable_fst.snd)).prodMk measurable_snd)
      (fun _ => rfl)
  · intro l
    exact Model.equivariant_map copy_meas ((MeasurePreserving.id ν).prod (h.right l))
      (measurable_fst.prodMk (measurable_snd.fst.prodMk ((hc l).comp measurable_snd.snd)))
      (fun _ => rfl)
  · have hi : Function.Injective (copyParam (I := I) (Y := Y)) := by
      rintro ⟨a,b,c⟩ ⟨d,e,f⟩ he
      simp only [copyParam,Prod.mk.injEq] at he ⊢
      exact ⟨he.1.1,he.1.2,he.2.2⟩
    have hc' : Continuous (copyParam (I := I) (Y := Y)) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk (continuous_fst.prodMk continuous_snd.snd)
    apply (hc'.isClosedEmbedding hi).measurableEmbedding.ae_map_iff.mpr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h.orbit] with p hp
    obtain ⟨l,hl⟩ := hp
    exact ⟨l,Prod.ext rfl hl⟩

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [IsFiniteMeasure μ]

include h in
theorem fixed_shared {A B : I → Y → ℂ}
    (ha : Continuous (Function.uncurry A)) (hb : Continuous (Function.uncurry B))
    {δ : ℝ} (hl : ∀ l, ‖∫ z, ∫ y, A z y * conj (B z (R l y)) ∂μ ∂ν‖ ≤ δ) :
    ‖∫ z, ∫ p, A z p.1 * conj (B z p.2) ∂ρ ∂ν‖ ≤ δ := by
  let F := fun p : (I × Y) × I × Y =>
    Function.uncurry A p.1 * conj (Function.uncurry B p.2)
  have hc : Continuous F :=
    (ha.comp continuous_fst).mul (Complex.continuous_conj.comp (hb.comp continuous_snd))
  have hc' : Continuous (F ∘ (copyParam (I := I) (Y := Y))) :=
    hc.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
      (continuous_fst.prodMk continuous_snd.snd))
  have he : (∫ p, F p ∂(ν.prod ρ).map copyParam) =
      (∫ z, ∫ p, A z p.1 * conj (B z p.2) ∂ρ ∂ν) := by
    rw [integral_map copy_meas.aemeasurable hc.aestronglyMeasurable]
    exact integral_prod _ (hc'.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [← he]
  refine (h.shared ν).fixed ha hb fun l => ?_
  have hR : Continuous (fun p : I × Y => (p.1,R l p.2)) :=
    continuous_fst.prodMk (h.cont.comp (continuous_const.prodMk continuous_snd))
  have ht := ha.mul (Complex.continuous_conj.comp (hb.comp hR))
  have hi : Integrable (fun p : I × Y => A p.1 p.2 * conj (B p.1 (R l p.2))) (ν.prod μ) :=
    ht.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact le_trans (le_of_eq (congrArg norm (integral_prod _ hi))) (hl l)

#print axioms shared
#print axioms fixed_shared
end Cyclic.Orders.Nil.FaceLaw
end
