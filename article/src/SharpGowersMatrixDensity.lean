import SharpGowersMatrixWeak
import SharpPartnersMeasureHaar

/-! From triangle mass to parallelogram mass on a Haar group. The only
Fubini exchanges here are with respect to finite measures. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Cyclic.Sharp.MatrixCoeff
open Euclid
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] {m μ : Measure X} {w : X → ℝ}

def law (m : Measure X) (w : X → ℝ) := m.withDensity (fun x => ENNReal.ofReal (w x))

theorem law_integral (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (g : X → ℝ) :
    (∫ x, g x ∂law m w) = ∫ x, w x * g x ∂m := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _),smul_eq_mul]

theorem law_mass (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x) :
    law m w Set.univ = ENNReal.ofReal (∫ x, w x ∂m) := by
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)]

theorem law_subprob (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x)
    (hm : (∫ x, w x ∂m) ≤ 1) : law m w Set.univ ≤ 1 := by
  rw [law_mass hi h0]
  exact (ENNReal.ofReal_le_ofReal hm).trans_eq ENNReal.ofReal_one

theorem finite_of_subprob (hm : μ Set.univ ≤ 1) : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt hm ENNReal.one_lt_top⟩

theorem integrable_unit [IsFiniteMeasure μ] (hw : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) : Integrable w μ :=
  Integrable.of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

theorem law_mono (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1)
    {f : X → ℝ} (hf : Integrable f m) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂law m w) ≤ ∫ x, f x ∂m := by
  rw [law_integral hw h0]
  exact integral_mono_of_nonneg (Eventually.of_forall (fun x => mul_nonneg (h0 x) (hf0 x)))
    hf (Eventually.of_forall fun x => mul_le_of_le_one_left (hf0 x) (h1 x))

theorem real_mean_sq [IsFiniteMeasure μ] (hm : μ Set.univ ≤ 1)
    (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) :
    (∫ x, w x ∂μ)^2 ≤ ∫ x, (w x)^2 ∂μ := by
  have hi : Integrable (fun x => (w x:ℂ)) μ :=
    (integrable_unit hw h0 h1).ofReal
  have h2 : Integrable (fun x => (w x)^2) μ :=
    integrable_unit (hw.pow_const _) (fun _ => sq_nonneg _)
      (fun x => (pow_le_pow_left₀ (h0 x) (h1 x) 2).trans_eq (one_pow _))
  have h := norm_mean_sq hm hi h2 (fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs])
  simpa only [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

variable [AddCommGroup X] [MeasurableAdd₂ X]

def conv (μ : Measure X) (w : X → ℝ) (x : X) := ∫ s, w (s+x) ∂μ

theorem conv_measurable [IsFiniteMeasure μ] (hw : Measurable w) : Measurable (conv μ w) := by
  have h : Measurable (Function.uncurry (fun x s => w (s+x))) :=
    hw.comp (measurable_snd.add measurable_fst)
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem conv_bound [IsFiniteMeasure μ] (hm : μ Set.univ ≤ 1)
    (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) (x : X) :
    0 ≤ conv μ w x ∧ conv μ w x ≤ 1 := by
  refine ⟨integral_nonneg (fun _ => h0 _),?_⟩
  have hi : Integrable (fun s => w (s+x)) μ := integrable_unit (by fun_prop)
    (fun _ => h0 _) (fun _ => h1 _)
  apply le_trans (integral_mono hi (integrable_const (1:ℝ)) (fun _ => h1 _))
  rw [integral_const,smul_eq_mul,mul_one,Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hm).trans_eq ENNReal.toReal_one

variable [m.IsAddLeftInvariant]

theorem translated (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x) (x : X) :
    (∫ t, w (t-x) ∂law m w) = conv (law m w) w x := by
  rw [law_integral hw h0,conv,law_integral hw h0]
  rw [← integral_add_left_eq_self (μ := m) (fun t => w t * w (t-x)) x]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    dsimp only
    rw [add_sub_cancel_left,add_comm x t,mul_comm])

theorem shifted_pair (hw : Measurable w) (hi : Integrable w m)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) (s t : X) :
    (∫ x, w (s+x)*w (t+x) ∂law m w) ≤ ∫ y, w (t+y-s) ∂law m w := by
  have hf : Integrable (fun x => w (s+x) * w (t+x)) m :=
    (hi.comp_add_left s).mul_bdd (g := fun x => w (t+x)) (c := 1)
      (hi.comp_add_left t).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (h0 _)]; exact h1 _)
  apply le_trans (law_mono hw h0 h1 hf (fun _ => mul_nonneg (h0 _) (h0 _)))
  apply le_of_eq
  rw [law_integral hw h0]
  conv_rhs => rw [← integral_add_left_eq_self (μ := m) (fun y => w y * w (t+y-s)) s]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [show t + (s+x) - s = t+x by abel])

#print axioms shifted_pair


theorem conv_square [IsFiniteMeasure μ] (hw : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) :
    (∫ x, (conv μ w x)^2 ∂μ) =
      ∫ q, ∫ x, w (q.1+x)*w (q.2+x) ∂μ ∂μ.prod μ := by
  let F := fun (x : X) (q : X × X) => w (q.1+x) * w (q.2+x)
  have hF (x q) : 0 ≤ F x q := mul_nonneg (h0 _) (h0 _)
  have hF' (x q) : F x q ≤ 1 := mul_le_one₀ (h1 _) (h0 _) (h1 _)
  have he (x : X) : (conv μ w x)^2 = ∫ q, F x q ∂μ.prod μ := by
    rw [integral_prod _ (integrable_unit (by unfold F; fun_prop) (hF x) (hF' x))]
    unfold conv F
    simp only [integral_const_mul,integral_mul_const,sq]
  simp only [he]
  apply integral_integral_swap (f := F)
  exact integrable_unit (by unfold F Function.uncurry; fun_prop)
    (fun _ => hF _ _) (fun _ => hF' _ _)

variable [MeasurableNeg X]

def fourth (w : X → ℝ) (q : Three X) := w (q.2.1+q.2.2-q.1)

theorem fourth_int [IsFiniteMeasure μ] (hw : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) :
    Integrable (fourth w) (μ.prod (μ.prod μ)) :=
  integrable_unit (by unfold fourth; fun_prop) (fun _ => h0 _) (fun _ => h1 _)

theorem fourth_split [IsFiniteMeasure μ] (hw : Measurable w)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) :
    (∫ q, fourth w q ∂μ.prod (μ.prod μ)) =
    ∫ q, ∫ x, w (q.2+x-q.1) ∂μ ∂μ.prod μ := by
  have hi : Integrable (fun z : (X × X) × X => w (z.1.2 + z.2 - z.1.1)) ((μ.prod μ).prod μ) :=
    integrable_unit (by fun_prop) (fun _ => h0 _) (fun _ => h1 _)
  rw [integral_prod _ (fourth_int hw h0 h1), integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  exact integral_prod (fun q : X × X => w (q.1+q.2-s))
    (integrable_unit (by fun_prop) (fun _ => h0 _) (fun _ => h1 _))

theorem triangle_to_four (hw : Measurable w) (hi : Integrable w m)
    (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) (hm : (∫ x, w x ∂m) ≤ 1) :
    (∫ s, ∫ t, w (t-s) ∂law m w ∂law m w)^2 ≤
      ∫ q, fourth w q ∂(law m w).prod ((law m w).prod (law m w)) := by
  have hm' := law_subprob hi h0 hm
  let μ := law m w
  let _ : IsFiniteMeasure μ := finite_of_subprob hm'
  have hbound := conv_bound hm' hw h0 h1
  simp only [translated hw h0]
  apply le_trans (real_mean_sq hm' (conv_measurable hw) (fun x => (hbound x).1)
    (fun x => (hbound x).2))
  have hI : Integrable (fun z : (X × X) × X => w (z.1.2+z.2-z.1.1)) ((μ.prod μ).prod μ) :=
    integrable_unit (by fun_prop) (fun _ => h0 _) (fun _ => h1 _)
  rw [conv_square hw h0 h1,fourth_split hw h0 h1]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => mul_nonneg (h0 _) (h0 _)))
    hI.integral_prod_left (Eventually.of_forall fun _ => shifted_pair hw hi h0 h1 _ _)

#print axioms triangle_to_four
end Cyclic.Sharp.MatrixCoeff
