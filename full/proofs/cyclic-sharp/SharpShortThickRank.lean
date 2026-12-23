import SharpShortThickCount

/-! Passing the internal cube count to low-rank joint Fourier mass.
The auxiliary signal is normalized only for the application of the
Haar rank theorem. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    {S : Finset (Z m)}

lemma eps_positive (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_one (n : ℕ) : eps n ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

lemma eps_antitone : Antitone eps := fun _ _ h =>
  div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) h)

def normalized (n : ℕ) (D : Set (Ext M)) (S : Finset (Z m)) (x : Torus (d+m)) :=
  (eps n : ℂ) * signal D S x

lemma normalized_measurable (hD : MeasurableSet D) (n : ℕ) (S : Finset (Z m)) :
    Measurable (normalized n D S) := measurable_const.mul (signal_measurable hD S)

lemma normalized_bound (h : Supported D S) (hs : Size n D) (x : Torus (d+m)) :
    ‖normalized n D S x‖ ≤ 1 := by
  rw [normalized,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_positive _)]
  exact (mul_le_mul_of_nonneg_left (signal_bound h hs x) (eps_positive n).le).trans_eq
    (div_mul_cancel₀ 1 (show (2:ℝ)^n ≠ 0 by positivity))

lemma normalized_cube (n : ℕ) (D : Set (Ext M)) (S : Finset (Z m)) (z : CubeArgs 3 (d+m)) :
    cubeFn 3 (normalized n D S) z =
      ((eps n ^ 8 : ℝ) : ℂ) * cubeFn 3 (signal D S) z := by
  simp only [cubeFn,Gowers.cube,normalized,Gowers.twist_mul,Gowers.twist_real,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_finset,Fintype.card_fin,Complex.ofReal_pow]
  rfl

theorem count_lower (hD : MeasurableSet D) (h : Supported D S) (hs : Size n D)
    (hw : NoWrap D) (hc : 0 < count M D) :
    eps n ^ 8 * count M D ≤ ‖torusAvg 3 (normalized n D S)‖ := by
  obtain ⟨hi,he⟩ := count_eq hD hc
  have hp := paired_cubes d m
  have hf := normalized_measurable hD n S
  have hb := normalized_bound h hs
  have hj := cubeFn_integrable hf hb 3
  have hk := hp.integrable_comp_of_integrable hj
  unfold Function.comp at hk
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [torusAvg_prod 3 hf hb, integral_comp hp hj,integral_prod _ hk,he,← integral_const_mul]
  refine le_trans ?_ (integral_re hk.integral_prod_left).le
  refine integral_mono (hi.const_mul _) hk.integral_prod_left.re ?_
  intro x
  change eps n ^ 8 * Measure.count.real (sectionSet D x) ≤
    (∫ y, cubeFn 3 (normalized n D S) (combine (pair d m) (x,y)) ∂cubeMeasure 3 m).re
  simp only [normalized_cube,integral_const_mul,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (vertical_lower h hw x) (pow_nonneg (eps_positive _).le _)

theorem normalized_large (hD : MeasurableSet D) (h : Supported D S) (hs : Size n D)
    (hw : NoWrap D) (hc : eps n ≤ count M D) :
    eps (2*n) ≤ torusU 3 (normalized n D S) := by
  apply (pow_le_pow_iff_left₀ (eps_positive _).le (by unfold torusU; positivity)
    (by positivity : (2:ℕ)^3 ≠ 0)).mp
  rw [Transfer.power]
  have he : eps (2*n) = eps n * eps n := by rw [two_mul,eps,eps,pow_add,div_mul_div_comm,one_mul]
  rw [he,mul_pow]
  exact (mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one (eps_positive n).le (eps_one n) (by positivity)).trans hc)
    (pow_nonneg (eps_positive n).le _)).trans
    (count_lower hD h hs hw ((eps_positive n).trans_le hc))

lemma normalized_mass_le (D : Set (Ext M)) (S : Finset (Z m)) (n : ℕ)
    (W : Finset (Z (d+m))) :
    mass (mFourierCoeff (normalized n D S)) W ≤ mass (mFourierCoeff (signal D S)) W := by
  apply sum_le_sum
  intro w _
  have he : mFourierCoeff (normalized n D S) w = (eps n : ℂ) * mFourierCoeff (signal D S) w := by
    rw [coeff_integral,coeff_integral,← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_left_comm _ _ _)
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_positive _)]
  exact pow_le_pow_left₀ (mul_nonneg (eps_positive n).le (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) (eps_one n)) _

theorem joint_rank :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n : ℕ} {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
      {S : Finset (Z m)}, 2 ≤ n → MeasurableSet D → Supported D S → Size n D →
      NoWrap D → eps n ≤ count M D →
        ∃ W : Finset (Z (d+m)), rank W ≤ C*n ∧
          eps (C*n) ≤ mass (mFourierCoeff (signal D S)) W := by
  obtain ⟨C,hC,H⟩ := haar_three
  refine ⟨C*3,by omega,?_⟩
  intro d m n M D S hn hD h hs hw hc
  obtain ⟨W,hr,hm⟩ := H _ _ (eps_positive (2*n)) (eps_one _) _
    (normalized_measurable hD n S).aestronglyMeasurable
    (Filter.Eventually.of_forall (normalized_bound h hs)) (normalized_large hD h hs hw hc)
  have he : 2 / eps (2*n) = 2 * (2:ℝ)^(2*n) := by rw [eps,one_div,div_inv_eq_mul]
  have hn' : 2*n+1 ≤ 3*n := by omega
  refine ⟨W,?_,?_⟩
  · rw [he,Select.log_eps_param,pow_one,← Nat.cast_add_one,← Nat.cast_mul] at hr
    rw [Nat.mul_assoc]
    exact (Nat.cast_le.mp hr).trans (Nat.mul_le_mul_left _ hn')
  · have e : (eps (2*n)/2)^C = eps (C*(2*n+1)) := by
      rw [eps,div_div,← pow_succ,div_pow,one_pow,eps,mul_comm C,pow_mul]
    rw [e] at hm
    exact (eps_antitone (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn')).trans
      (hm.trans (normalized_mass_le _ _ _ _))

#print axioms count_lower
#print axioms normalized_large
#print axioms joint_rank
end Cyclic.Sharp.Thick
end
