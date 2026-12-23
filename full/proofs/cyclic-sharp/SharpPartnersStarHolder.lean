import SharpPartnersStarProduct

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

structure Base {G : Type} [MeasurableSpace G] (m : Measure G) (p : G → ℝ) : Prop where
  meas : Measurable p
  nn : ∀ x, 0 ≤ p x
  integrable : Integrable p m
  subprob : (∫ x, p x ∂m) ≤ 1

structure Admissible {G : Type} [AddCommGroup G] [MeasurableSpace G]
    (m : Measure G) (p : G → ℝ) (I : Param G → ℝ) : Prop where
  meas : Measurable I
  nn : 0 ≤ᵐ[law m] I
  le : I ≤ᵐ[law m] bound p

variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    {m : Measure G} {p : G → ℝ} {I : Param G → ℝ}

lemma Base.mass (h : Base m p) : density m p Set.univ ≤ 1 := by
  rw [density_mass h.integrable h.nn]
  exact (ENNReal.ofReal_le_ofReal h.subprob).trans_eq ENNReal.ofReal_one

lemma Base.finite (h : Base m p) : IsFiniteMeasure (density m p) :=
  ⟨h.mass.trans_lt ENNReal.one_lt_top⟩

lemma integrable_le_one {μ : Measure X} {f : X → ℝ} (hm : Measurable f) (hn : 0 ≤ᵐ[μ] f)
    (h : density μ f Set.univ ≤ 1) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 := by
  rw [density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (h.trans_lt ENNReal.one_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma bound_eq (hp : ∀ x, 0 ≤ p x) (z : Param G) :
    ENNReal.ofReal (bound p z) =
      ∏ j : Vertex, ENNReal.ofReal (w p j z) ^ (1/16:ℝ) := by
  have h (i) (_ : i ∈ univ) := w_nn hp i z
  rw [bound,← ENNReal.ofReal_rpow_of_nonneg (prod_nonneg h) (by norm_num),
    ENNReal.ofReal_prod_of_nonneg h,ENNReal.prod_rpow_of_nonneg (by norm_num)]

theorem holder (hp : Base m p) (hi : Admissible m p I) (S : Set (Param G)) (hs : MeasurableSet S) :
    density (law m) I S ≤ (∏ j, density (law m) (w p j) S) ^ (1/16:ℝ) := by
  simp only [density,withDensity_apply _ hs]
  rw [← ENNReal.prod_rpow_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)]
  apply le_trans _ (ENNReal.lintegral_prod_norm_pow_le (μ := (law m).restrict S) univ
    (f := fun j z => ENNReal.ofReal (w p j z))
    (fun i _ => (measurable_w hp.meas i).ennreal_ofReal.aemeasurable)
    (p := fun _ => 1/16) (by rw [sum_const,card_univ,card_vertex]; norm_num)
    (fun _ _ => by norm_num))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hi.le] with z hz
  rw [← bound_eq hp.nn]
  exact ENNReal.ofReal_le_ofReal hz

variable [SFinite m] [m.IsAddLeftInvariant]

lemma star_total (hp : Base m p) (j : Vertex) : density (law m) (w p j) Set.univ ≤ 1 := by
  let _ := hp.finite
  have h := law_total hp.mass
  rw [← star_law hp.meas hp.nn j,Measure.map_apply (measurable_coords _)
    MeasurableSet.univ,Set.preimage_univ] at h
  exact h

lemma star_integral (hp : Base m p) (j : Vertex) :
    Integrable (w p j) (law m) ∧ (∫ z, w p j z ∂law m) ≤ 1 :=
  integrable_le_one (measurable_w hp.meas _) (ae_of_all _ (w_nn hp.nn j)) (star_total hp j)

theorem integral_le_one (hp : Base m p) (hi : Admissible m p I) :
    Integrable I (law m) ∧ (∫ z, I z ∂law m) ≤ 1 := by
  apply integrable_le_one hi.meas hi.nn
  apply (holder hp hi Set.univ MeasurableSet.univ).trans
  have h : (∏ j, density (law m) (w p j) Set.univ) ≤ 1 :=
    (prod_le_prod' (fun j _ => star_total hp j)).trans_eq (by simp)
  exact (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq (ENNReal.one_rpow _)

#print axioms holder
#print axioms integral_le_one

end Cyclic.Sharp.Star
end
