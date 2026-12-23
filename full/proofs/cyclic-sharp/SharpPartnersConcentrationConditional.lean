import SharpPartnersConcentrationHolder

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false
variable {G H X : Type} [AddCommGroup G] [MeasurableSpace G]
  [AddCommGroup H] [MeasurableSpace H] [AddCommGroup X] [MeasurableSpace X]
  {m : Measure G} {τ : Measure H} {ρ : Measure X} [SFinite m] [SFinite τ]
  {T : Param X → ℂ} {f : X → ℂ} {e : G × H ≃+ X} {S : Set G}

omit [MeasurableSpace G] [MeasurableSpace X] in
lemma fibrePower_nn (τ : Measure H) (e : G × H ≃+ X) (f : X → ℂ) (x : G) :
    0 ≤ fibrePower τ e f x := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

theorem fibrePower_base (he : MeasurePreserving e (m.prod τ) ρ)
    (hp : Base ρ (power f)) : Base m (fibrePower τ e f) := by
  have hi : Integrable (power f ∘ e) (m.prod τ) :=
    (he.integrable_comp hp.meas.aestronglyMeasurable).mpr hp.integrable
  have hm := hp.meas.comp he.measurable
  refine ⟨(StronglyMeasurable.integral_prod_right
    (f := fun x y => power f (e (x,y))) hm.stronglyMeasurable).measurable,
    fibrePower_nn _ _ _,hi.integral_prod_left,?_⟩
  have h := hp.subprob
  rw [← he.map_eq,integral_map he.measurable.aemeasurable hp.meas.aestronglyMeasurable] at h
  exact (integral_prod _ hi).symm.le.trans h

omit [MeasurableSpace H] [MeasurableSpace G] [SFinite τ] in
lemma zipped_norm (hT : Reflect.Phase T) (e : G × H ≃+ X) (f : X → ℂ) (x : Param G)
    (y : Param H) :
    ‖Reflect.integrand T (Reflect.same f) (zip e (x,y))‖ =
      ∏ j, power f (e (point j x,point j y)) ^ (5/16:ℝ) := by
  rw [Reflect.integrand_norm hT]
  apply Fintype.prod_equiv Reflect.toStar
  intro v
  rw [Reflect.point_eq,zip_point,power,← Real.rpow_mul (norm_nonneg _),
    show (16/5:ℝ)*(5/16) = 1 by norm_num,Real.rpow_one]
  rfl

lemma point_ae [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant]
    {P : G → Prop} (h : ∀ᵐ x ∂m, P x) :
    ∀ᵐ z ∂law m, ∀ j, P (point j z) := by
  apply ae_all_iff.mpr
  intro j
  have hh : ∀ᵐ t ∂law m, P t.1 := Measure.quasiMeasurePreserving_fst.ae h
  exact (coords_preserving m j).quasiMeasurePreserving.ae hh

variable [MeasurableAdd₂ H] [MeasurableNeg H] [τ.IsAddLeftInvariant]

lemma conditional_point (he : Measurable e) (hp : Measurable (power f))
    (hT : Reflect.Phase T) (x : Param G)
    (hx : ∀ j, Integrable (fun y => power f (e (point j x,y))) τ) :
    ‖conditional τ e T f x‖ ≤ bound (fibrePower τ e f) x := by
  let P := fun j y => power f (e (point j x,y))
  have hm (j) : Measurable (P j) := hp.comp (he.comp (measurable_const.prodMk measurable_id))
  have hn (j y) : 0 ≤ P j y := Real.rpow_nonneg (norm_nonneg _) _
  have h := varying_holder hm hx hn
  rw [bound_formula (fibrePower_nn _ _ _)]
  have hr (j : Vertex) (_ : j ∈ univ) :
      0 ≤ fibrePower τ e f (point j x) ^ (5/16:ℝ) :=
    Real.rpow_nonneg (fibrePower_nn _ _ _ _) _
  apply (ENNReal.ofReal_le_ofReal_iff (prod_nonneg hr)).mp
  rw [ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp_rw [← ofReal_norm,zipped_norm hT]
  exact h

variable [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant]

theorem conditional_bound (he : MeasurePreserving e (m.prod τ) ρ)
    (hp : Base ρ (power f)) (hT : Reflect.Phase T) :
    ∀ᵐ z ∂law m, ‖conditional τ e T f z‖ ≤ bound (fibrePower τ e f) z := by
  have hi : Integrable (power f ∘ e) (m.prod τ) :=
    (he.integrable_comp hp.meas.aestronglyMeasurable).mpr hp.integrable
  filter_upwards [point_ae hi.prod_right_ae] with z hz
  exact conditional_point he.measurable hp.meas hT z hz

#print axioms fibrePower_base
#print axioms conditional_bound

end Cyclic.Sharp.Star
end
