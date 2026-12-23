import SharpShortThickRank

/-! Conditional weights along a horizontal torus. Keep every point in
a fibre once its own density exceeds the threshold. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal
set_option autoImplicit false

variable {d s m n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    {S : Finset (Z m)} {ι : Torus s →+ Torus d}

def orbit (ι : Torus s →+ Torus d) (x : Ext M) (t : Torus s) :=
  Ext.mk M (x.base + ι t) x.label

lemma orbit_measurable (hi : Measurable ι) :
    Measurable (Function.uncurry (orbit (M := M) ι)) :=
  Ext.mk_meas (((Ext.measurable_base M).comp measurable_fst).add (hi.comp measurable_snd))
    ((Ext.measurable_label M).comp measurable_fst)

lemma orbit_set (hD : MeasurableSet D) (hi : Measurable ι) (x : Ext M) :
    MeasurableSet {t | orbit ι x t ∈ D} :=
  measurable_prodMk_left ((orbit_measurable hi) hD)

def weight (D : Set (Ext M)) (ι : Torus s →+ Torus d) (x : Ext M) :=
  (haar s).real {t | orbit ι x t ∈ D}

lemma weight_measurable (hD : MeasurableSet D) (hi : Measurable ι) :
    Measurable (weight D ι) :=
  Restriction.fibre_measurable (haar s) ((orbit_measurable hi) hD)

lemma weight_nonneg (D : Set (Ext M)) (ι : Torus s →+ Torus d) (x : Ext M) :
    0 ≤ weight D ι x := measureReal_nonneg

lemma weight_le_one (D : Set (Ext M)) (ι : Torus s →+ Torus d) (x : Ext M) :
    weight D ι x ≤ 1 := measureReal_le_one

lemma weight_shift (hD : MeasurableSet D) (hi : Measurable ι) (x : Ext M) (t : Torus s) :
    weight D ι (orbit ι x t) = weight D ι x := by
  have h := (measurePreserving_add_left (haar s) t).measureReal_preimage
    (orbit_set hD hi x).nullMeasurableSet
  unfold weight
  refine Eq.trans ?_ h
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,orbit,Ext.mk_base,Ext.mk_label,map_add,add_assoc]

def heavy (D : Set (Ext M)) (ι : Torus s →+ Torus d) (ρ : ℝ) :=
  {x | x ∈ D ∧ ρ ≤ weight D ι x}

lemma heavy_sub (D : Set (Ext M)) (ι : Torus s →+ Torus d) (ρ : ℝ) :
    heavy D ι ρ ⊆ D := fun _ hx => hx.1

lemma heavy_measurable (hD : MeasurableSet D) (hi : Measurable ι) (ρ : ℝ) :
    MeasurableSet (heavy D ι ρ) :=
  hD.inter (measurableSet_le measurable_const (weight_measurable hD hi))

lemma heavy_eq (hD : MeasurableSet D) (hi : Measurable ι) {x : Ext M} {ρ : ℝ}
    (hx : ρ ≤ weight D ι x) : weight (heavy D ι ρ) ι x = weight D ι x := by
  unfold weight
  congr 1
  ext t
  exact ⟨fun ht => ht.1,fun ht => ⟨ht,hx.trans_eq (weight_shift hD hi _ _).symm⟩⟩

lemma heavy_weight (hD : MeasurableSet D) (hi : Measurable ι) {ρ : ℝ}
    (x : Ext M) (hx : x ∈ heavy D ι ρ) : ρ ≤ weight (heavy D ι ρ) ι x := by
  rw [heavy_eq hD hi hx.2]
  exact hx.2

lemma weight_sq_le (hD : MeasurableSet D) (hi : Measurable ι)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Ext M) :
    weight D ι x ^ 2 ≤ ρ * weight D ι x + weight (heavy D ι ρ) ι x := by
  have hp := weight_nonneg D ι x
  rw [sq]
  rcases le_total ρ (weight D ι x) with h|h
  · rw [heavy_eq hD hi h]
    exact (mul_le_of_le_one_left hp (weight_le_one _ _ _)).trans
      (le_add_of_nonneg_left (mul_nonneg hρ hp))
  · exact (mul_le_mul_of_nonneg_right h hp).trans (le_add_of_nonneg_right (weight_nonneg _ _ _))

lemma finite_measure (h : Supported D S) : Ext.μ M D ≠ ∞ := by
  have hb : D ⊆ (Set.univ : Set (Torus d)) ×ˢ (↑S : Set (Z m)) :=
    fun x hx => ⟨Set.mem_univ _,h x hx⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hb)
  change (haar d).prod Measure.count _ ≠ ∞
  rw [Measure.prod_prod,measure_univ,one_mul,Measure.count_apply_finset]
  finiteness

lemma labels_integral (hD : MeasurableSet D) (h : Supported D S) :
    Integrable (fun a => Measure.count.real (Labels D a)) (haar d) ∧
      (∫ a, Measure.count.real (Labels D a) ∂haar d) = (Ext.μ M).real D :=
  Restriction.fibre_integral ((Ext.measurePreserving_mk M).measurable hD) (finite_measure h)

theorem measure_bound (hD : MeasurableSet D) (h : Supported D S) (hs : Size n D) :
    (Ext.μ M).real D ≤ (2:ℝ)^n := by
  obtain ⟨hi,he⟩ := labels_integral hD h
  rw [← he]
  refine le_trans (integral_mono hi (integrable_const ((2:ℝ)^n)) ?_) ?_
  · intro a
    dsimp only
    rw [labelSet h,Measure.real_def,Measure.count_apply_finset,ENNReal.toReal_natCast]
    exact_mod_cast labelSet_card h hs a
  · simp

lemma weight_int (hD : MeasurableSet D) (hi : Measurable ι) (l : Z m) :
    Integrable (fun a => weight D ι (Ext.mk M a l)) (haar d) :=
  Integrable.of_bound ((weight_measurable hD hi).comp
    (Ext.mk_meas measurable_id measurable_const)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (weight_nonneg _ _ _)]
      exact weight_le_one _ _ _)

lemma weight_integral (hD : MeasurableSet D) (hi : Measurable ι) (l : Z m) :
    (∫ a, weight D ι (Ext.mk M a l) ∂haar d) =
      ∫ a, (if Ext.mk M a l ∈ D then 1 else 0 : ℝ) ∂haar d := by
  let F (a : Torus d) (t : Torus s) : ℝ := if Ext.mk M (a+ι t) l ∈ D then 1 else 0
  have hf : Integrable (Function.uncurry F) ((haar d).prod (haar s)) := by
    have hm : Measurable (Function.uncurry F) :=
      Measurable.ite ((Ext.mk_meas (measurable_fst.add (hi.comp measurable_snd))
        measurable_const) hD) measurable_const measurable_const
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with x
    simp only [Function.uncurry,F]
    split <;> norm_num
  have h (a : Torus d) : weight D ι (Ext.mk M a l) = ∫ t, F a t ∂haar s :=
    (integral_indicator_one (μ := haar s) (orbit_set hD hi (Ext.mk M a l))).symm
  simp_rw [h]
  rw [integral_integral_swap hf]
  have ht (t : Torus s) : (∫ a, F a t ∂haar d) =
      ∫ a, (if Ext.mk M a l ∈ D then 1 else 0 : ℝ) ∂haar d :=
    integral_add_right_eq_self (μ := haar d) (fun a => if Ext.mk M a l ∈ D then (1:ℝ) else 0) (ι t)
  simp only [ht,integral_const,probReal_univ,one_smul]

lemma sum_weights_integrable (hD : MeasurableSet D) (hi : Measurable ι) (S : Finset (Z m)) :
    Integrable (fun a => ∑ l ∈ S, weight D ι (Ext.mk M a l)) (haar d) :=
  integrable_finsetSum _ (fun l _ => weight_int hD hi l)

theorem sum_weights (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S) :
    (∫ a, ∑ l ∈ S, weight D ι (Ext.mk M a l) ∂haar d) = (Ext.μ M).real D := by
  rw [integral_finsetSum _ (fun l _ => weight_int hD hi l),← (labels_integral hD h).2]
  have hj (l : Z m) : Integrable (fun a => if Ext.mk M a l ∈ D then (1:ℝ) else 0) (haar d) :=
    (integrable_const (1:ℝ)).indicator ((Ext.mk_meas measurable_id measurable_const) hD)
  simp_rw [weight_integral hD hi]
  rw [← integral_finsetSum _ (fun l _ => hj l)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [labelSet h,Measure.real_def,Measure.count_apply_finset,ENNReal.toReal_natCast,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]

#print axioms heavy_weight
#print axioms finite_measure
#print axioms measure_bound
#print axioms sum_weights
end Cyclic.Sharp.Thick
end
