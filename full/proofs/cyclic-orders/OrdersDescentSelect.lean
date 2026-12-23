import OrdersDescentFourth

/-! Selection without an alphabet loss. A contribution at least the square
of the initial threshold is carried by one central frequency. -/
noncomputable section
namespace Cyclic.Orders.Nil.Central
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z eps haar)
open scoped Classical BigOperators
set_option autoImplicit false
variable {a d t : ℕ} {G : Model d} (A : Central G t)

theorem mass_parseval (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1) :
    HasSum (fun χ => mass G (A.mode F χ)) (mass G F) := by
  have hs : Summable (fun χ => mass G (A.mode F χ)) :=
    summable_of_sum_le (c := 1) (fun _ => mass_nn _) (A.mass_sum F hF)
  have hi (χ : Z t) : Integrable (fun x => ‖A.mode F χ x‖^2) G.haar :=
    ((A.mode F χ).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht := hasSum_integral_of_summable_integral_norm hi (by
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact hs)
  have he (x : G.Space) : (∑' χ, ‖A.mode F χ x‖^2) = ∫ z, ‖F (A.act z x)‖^2 ∂haar t := by
    have hc : Continuous (fun z => F (A.act z x)) :=
      F.continuous.comp (A.continuous_act continuous_id continuous_const)
    exact (Sharp.torus_parseval (hc.memLp_of_hasCompactSupport (.of_compactSpace _))).tsum_eq
  simp only [he] at ht
  have hI : Integrable (Function.uncurry fun x z => ‖F (A.act z x)‖^2) (G.haar.prod (haar t)) :=
    ((((F.continuous.comp (A.continuous_act continuous_snd continuous_fst)).norm).pow
      2).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hq (z) : (∫ x, ‖F (A.act z x)‖^2 ∂G.haar) = mass G F := by
    unfold mass
    conv_rhs => rw [← (A.preserving z).map_eq]
    exact (integral_map (A.preserving z).measurable.aemeasurable
      (F.continuous.norm.pow 2).aestronglyMeasurable).symm
  rw [integral_integral_swap hI] at ht
  simpa only [hq,integral_const,probReal_univ,one_smul] using! ht

theorem edge_select_sq (ha : 2 ≤ a) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (h : η ≤ ‖A.edgeMean a F‖) :
    ∃ χ, η^2 ≤ ‖G.meanCube a (A.mode F χ)‖ := by
  let c := fun χ => G.meanCube a (A.mode F χ)
  let m := fun χ => mass G (A.mode F χ)
  have hs : HasSum c (A.edgeMean a F) := A.edge_sum a F hF (by omega)
  have hm : Summable m :=
    summable_of_sum_le (c := 1) (fun _ => mass_nn _) (A.mass_sum F hF)
  have ht : (∑' χ, m χ) ≤ 1 := le_of_tendsto hm.hasSum (Filter.Eventually.of_forall
    (A.mass_sum F hF))
  obtain ⟨j, hj⟩ : ∃ j, 0 < ‖c j‖ := by
    by_contra! hh
    have hz : c = 0 := funext fun j => norm_le_zero_iff.mp (hh j)
    rw [← hs.tsum_eq,hz,Pi.zero_def,tsum_zero,norm_zero] at h
    exact (not_le.mpr hη) h
  by_contra! hsmall
  have small (χ) (hp : 0 < ‖c χ‖) : ‖c χ‖ < η * m χ := by
    have hmχ : 0 ≤ m χ := mass_nn _
    have hle : ‖c χ‖ ≤ m χ ^ 2 := mean_le ha _ (A.mode_bound F hF χ)
    apply (sq_lt_sq₀ hp.le (mul_nonneg hη.le hmχ)).mp
    rw [mul_pow, sq ‖c χ‖]
    exact (mul_lt_mul_of_pos_right (hsmall χ) hp).trans_le
      (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  have hle (χ) : ‖c χ‖ ≤ η * m χ := by
    rcases (norm_nonneg (c χ)).eq_or_lt with he | hp
    · rw [← he]; exact mul_nonneg hη.le (mass_nn _)
    exact (small χ hp).le
  have hlt := Summable.tsum_lt_tsum hle (small j hj) hs.summable.norm (hm.mul_left η)
  rw [tsum_mul_left] at hlt
  rw [← hs.tsum_eq] at h
  exact (not_lt.mpr h) ((norm_tsum_le_tsum_norm hs.summable.norm).trans_lt
    (hlt.trans_le (mul_le_of_le_one_right hη.le ht)))

theorem edge_selection (ha : 2 ≤ a) (F : G.Readout) (hF : ∀ x, ‖F x‖ ≤ 1)
    {n : ℕ} (_hn : 2 ≤ n) (h : eps n ≤ ‖A.edgeMean a F‖) :
    ∃ χ, eps (3*n) ≤ ‖G.meanCube a (A.mode F χ)‖ := by
  obtain ⟨χ, hχ⟩ := A.edge_select_sq ha F hF (by unfold eps; positivity) h
  refine ⟨χ, le_trans ?_ hχ⟩
  rw [eps, eps,div_pow,one_pow,← pow_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms mass_parseval
#print axioms edge_select_sq
#print axioms edge_selection
end Cyclic.Orders.Nil.Central
end
