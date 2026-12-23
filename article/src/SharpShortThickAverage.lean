import SharpShortThickWeight

/-! Horizontal averaging preserves joint Fourier coefficients whose
horizontal components annihilate the averaging directions. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal ComplexConjugate
set_option autoImplicit false

variable {d s m n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    {S : Finset (Z m)} {ι : Torus s →+ Torus d}

theorem haar_average_coeff {f : Torus d → ℂ} {g : Torus s → Torus d} {R : ℝ}
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ R) (hg : Measurable g)
    (w : Z d) (hk : ∀ t, mFourier w (g t) = 1) :
    mFourierCoeff (fun x => ∫ t, f (x + g t) ∂haar s) w = mFourierCoeff f w := by
  let F (x : Torus d) (t : Torus s) := mFourier (-w) x * f (x + g t)
  have hi : Integrable (Function.uncurry F) ((haar d).prod (haar s)) := by
    have hm : Measurable (Function.uncurry F) :=
      ((mFourier (-w)).continuous.measurable.comp measurable_fst).mul
        (hf.comp (measurable_fst.add (hg.comp measurable_snd)))
    apply Integrable.of_bound hm.aestronglyMeasurable R
    filter_upwards with x
    simp only [Function.uncurry,F,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (((mFourier (-w)).norm_coe_le_norm _).trans_eq
      mFourier_norm)).trans (hb _)
  have he (t : Torus s) : (∫ x, F x t ∂haar d) = mFourierCoeff f w := by
    rw [coeff_integral,← integral_add_right_eq_self (fun x => mFourier (-w) x * f x) (g t)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [F,torus_char_add]
    rw [show mFourier (-w) (g t) = 1 by rw [mFourier_neg,hk,map_one],mul_one]
  rw [coeff_integral]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  simp only [he,integral_const,probReal_univ,one_smul]

def averaged (D : Set (Ext M)) (S : Finset (Z m)) (ι : Torus s →+ Torus d)
    (x : Torus (d+m)) :=
  trig S (fun l => (weight D ι (Ext.mk M (fst d m x) l) : ℂ)) (snd d m x)

theorem averaged_integral (hD : MeasurableSet D) (hi : Measurable ι) (S : Finset (Z m))
    (x : Torus (d+m)) :
    averaged D S ι x = ∫ t, signal D S (x + pair d m (ι t,0)) ∂haar s := by
  let A (l : Z m) := {t | orbit ι (Ext.mk M (fst d m x) l) t ∈ D}
  have h (l : Z m) : MeasurableSet (A l) := orbit_set hD hi _
  let F (l : Z m) := (A l).indicator (fun _ => mFourier l (snd d m x))
  have he (t : Torus s) : signal D S (x + pair d m (ι t,0)) = ∑ l ∈ S, F l t := by
    have hl : fst d m (x + pair d m (ι t,0)) = fst d m x + ι t :=
      congrArg (fst d m x + ·) (fst_pair _ _)
    have hr : snd d m (x + pair d m (ι t,0)) = snd d m x :=
      (congrArg (snd d m x + ·) (snd_pair _ _)).trans (add_zero _)
    rw [signal,univ_eq_attach,hl,hr]
    exact sum_attach S (fun l => F l t)
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => (integrable_const _).indicator (h l))]
  apply sum_congr rfl
  intro l _
  rw [integral_indicator_const _ (h l),Complex.real_smul]
  rfl

lemma averaged_measurable (hD : MeasurableSet D) (hi : Measurable ι) (S : Finset (Z m)) :
    Measurable (averaged D S ι) := by
  have hl : Measurable (fst d m : Torus (d+m) → Torus d) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hr : Measurable (snd d m : Torus (d+m) → Torus m) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  apply Finset.measurable_sum
  intro l _
  exact (Complex.measurable_ofReal.comp ((weight_measurable hD hi).comp
    (Ext.mk_meas hl measurable_const))).mul ((mFourier l).continuous.measurable.comp hr)

lemma averaged_bound (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    (hs : Size n D) (x : Torus (d+m)) : ‖averaged D S ι x‖ ≤ (2:ℝ)^n := by
  rw [averaged_integral hD hi]
  refine le_trans (norm_integral_le_of_norm_le_const (C := (2:ℝ)^n) ?_) (by simp)
  exact Filter.Eventually.of_forall fun _ => signal_bound h hs _

theorem averaged_coeff (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    (hs : Size n D) (w : Z (d+m)) (hk : ∀ t, mFourier (fst d m w) (ι t) = 1) :
    mFourierCoeff (averaged D S ι) w = mFourierCoeff (signal D S) w := by
  rw [funext (averaged_integral hD hi S)]
  refine haar_average_coeff (signal_measurable hD S) (signal_bound h hs)
    ((pair_preserving d m).measurable.comp (hi.prodMk measurable_const)) w ?_
  intro t
  simp only [Function.comp_apply,pair_char,hk,torus_char_zero,mul_one]

theorem averaged_mass (hD : MeasurableSet D) (hi : Measurable ι) (h : Supported D S)
    (hs : Size n D) (W : Finset (Z (d+m)))
    (hk : ∀ w ∈ W.image (fst d m), ∀ t, mFourier w (ι t) = 1) :
    mass (mFourierCoeff (signal D S)) W ≤ ∫ x, ‖averaged D S ι x‖^2 ∂haar (d+m) := by
  have hm : MemLp (averaged D S ι) 2 (haar (d+m)) :=
    MemLp.of_bound (averaged_measurable hD hi S).aestronglyMeasurable ((2:ℝ)^n)
      (Filter.Eventually.of_forall (averaged_bound hD hi h hs))
  refine le_trans (le_of_eq ?_) (torus_bessel hm W)
  apply sum_congr rfl
  intro w hw
  rw [averaged_coeff hD hi h hs w (hk _ (mem_image_of_mem _ hw))]

#print axioms haar_average_coeff
#print axioms averaged_integral
#print axioms averaged_mass
end Cyclic.Sharp.Thick
end
