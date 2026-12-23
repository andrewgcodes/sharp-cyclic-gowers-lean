import SharpGowersOverlapBridge

/-!
Averaging an autocorrelation along a subgroup of finite Haar mass
gives the autocorrelation of the projected function.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

variable {T : Type} [MeasurableSpace T] [AddCommGroup T] [MeasurableAdd₂ T] {ν : Measure T}
variable [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] [SFinite m] [m.IsAddLeftInvariant]
variable {σ : T →+ E} {g : E → ℂ}

def ac (m : Measure E) (g : E → ℂ) (a : E) := ∫ x, g x * conj (g (x+a)) ∂m

def project (ν : Measure T) (σ : T →+ E) (g : E → ℂ) (x : E) := ∫ t, g (x + σ t) ∂ν

omit [ν.IsAddLeftInvariant] [MeasurableAdd₂ T] [AddCommGroup T] in
theorem shifted_int {f : E → ℝ} (hf : Measurable f) (hi : Integrable f m) (a : T → E)
    (ha : Measurable a) :
    Integrable (fun z : T × E => f (z.2 + a z.1)) (ν.prod m) := by
  have he : Measurable (fun z : T × E => f (z.2 + a z.1)) := by fun_prop
  rw [integrable_prod_iff he.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun t => ?_
    simpa only [add_comm (a t)] using hi.comp_add_left (a t)
  · have he (t : T) : (∫ x, ‖f (x+a t)‖ ∂m) = ∫ x, ‖f x‖ ∂m := by
      simp_rw [add_comm _ (a t)]
      exact integral_add_left_eq_self (μ := m) (fun x => ‖f x‖) (a t)
    simp only [he]
    exact integrable_const _

omit [ν.IsAddLeftInvariant] [MeasurableAdd₂ T] in
theorem project_measurable (hσ : Measurable σ) (hg : Measurable g) :
    Measurable (project ν σ g) := by
  have he : Measurable (Function.uncurry (fun x t => g (x+σ t))) :=
    hg.comp (measurable_fst.add (hσ.comp measurable_snd))
  exact he.stronglyMeasurable.integral_prod_right.measurable

omit [IsProbabilityMeasure ν] [MeasurableSpace E] [MeasurableAdd₂ E] in
theorem project_invariant (ν : Measure T) [ν.IsAddLeftInvariant] (t : T) (x : E) :
    project ν σ g (x + σ t) = project ν σ g x := by
  unfold project
  conv_rhs => rw [← integral_add_left_eq_self (μ := ν) (fun u => g (x + σ u)) t]
  simp only [map_add,add_assoc]

omit [ν.IsAddLeftInvariant] [MeasurableAdd₂ T] in
theorem projection_int (hσ : Measurable σ) (hg : Measurable g) (hi : Integrable g m) :
    Integrable (project ν σ g) m ∧ (∫ x, project ν σ g x ∂m) = ∫ x, g x ∂m := by
  have h : Integrable (Function.uncurry (fun t x => g (x+σ t))) (ν.prod m) := by
    apply (shifted_int (ν := ν) hg.norm hi.norm _ hσ).mono'
      (hg.comp (measurable_snd.add (hσ.comp measurable_fst))).aestronglyMeasurable
    exact Eventually.of_forall (fun _ => le_rfl)
  refine ⟨h.integral_prod_right,?_⟩
  unfold project
  rw [← integral_integral_swap h]
  have he (t : T) : (∫ x, g (x+σ t) ∂m) = ∫ x, g x ∂m := by
    simp_rw [add_comm _ (σ t)]
    exact integral_add_left_eq_self _ _
  simp only [he,integral_const,probReal_univ,one_smul]

theorem projected_pair (hσ : Measurable σ) (hg : Measurable g)
    (hi : Integrable (fun x => ‖g x‖^2) m) (a : E) :
    Integrable (fun x => project ν σ g x * conj (project ν σ g (x+a))) m ∧
    (∫ t, ac m g (a+σ t) ∂ν) = ac m (project ν σ g) a := by
  have h : Integrable (Function.uncurry fun t x => g x * conj (g (x+(a+σ t)))) (ν.prod m) := by
    have h1 : Integrable (fun z : T × E => ‖g z.2‖^2) (ν.prod m) := by
      simpa using shifted_int (ν := ν) (hg.norm.pow_const 2) hi (fun _ => 0) measurable_const
    exact cross_int_of_sq (hg.comp measurable_snd)
      (hg.comp (measurable_snd.add (measurable_const.add (hσ.comp measurable_fst)))) h1
      (shifted_int (hg.norm.pow_const 2) hi (fun t => a+σ t) (measurable_const.add hσ))
  let b := fun x => g x * conj (project ν σ g (x+a))
  have he (x) : (∫ t, g x * conj (g (x+(a+σ t))) ∂ν) = b x := by
    simp only [b, project,add_assoc, integral_const_mul, integral_conj]
  have hb : Integrable b m := by
    have hv := h.integral_prod_right
    simp only [Function.uncurry,he] at hv
    exact hv
  have hbm : Measurable b :=
    hg.mul (continuous_star.measurable.comp ((project_measurable hσ hg).comp
      (measurable_id.add measurable_const)))
  have he' : project ν σ b = fun x => project ν σ g x * conj (project ν σ g (x+a)) := by
    funext x
    rw [project]
    have hs (t) : b (x+σ t) = g (x+σ t) * conj (project ν σ g (x+a)) := by
      unfold b
      rw [add_right_comm x (σ t) a,project_invariant]
    simp only [hs,integral_mul_const]
    rfl
  obtain ⟨h1,h2⟩ := projection_int (ν := ν) hσ hbm hb
  rw [he'] at h1 h2
  refine ⟨h1,?_⟩
  unfold ac
  rw [integral_integral_swap h, h2]
  simp only [he]

omit [MeasurableAdd₂ E] in
theorem ac_zero (m : Measure E) (g : E → ℂ) :
    ac m g 0 = (↑(power m g) : ℂ) := by
  simp only [ac,power,add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal]

theorem projected_energy (hσ : Measurable σ) (hg : Measurable g)
    (hi : Integrable (fun x => ‖g x‖^2) m) :
    Integrable (fun x => ‖project ν σ g x‖^2) m := by
  have ht := (projected_pair (ν := ν) hσ hg hi 0).1.norm
  simpa only [add_zero,norm_mul,Complex.norm_conj,sq] using ht

omit [SFinite m] in
theorem ac_max (hg : Measurable g) (hi : Integrable (fun x => ‖g x‖^2) m) (a : E) :
    ‖ac m g a‖ ≤ ‖ac m g 0‖ := by
  have hi' : Integrable (fun x => ‖g (x+a)‖^2) m := by
    simpa only [add_comm a] using hi.comp_add_left a
  have he : (∫ x, ‖g (x+a)‖^2 ∂m) = power m g := by
    simp_rw [add_comm _ a]
    exact integral_add_left_eq_self (fun x => ‖g x‖^2) a
  apply le_trans (norm_integral_le_integral_norm _)
  simp only [norm_mul, Complex.norm_conj]
  apply le_trans (cs (v := fun x => ‖g (x+a)‖) hg.norm (hg.comp (measurable_id.add measurable_const)).norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hi hi')
  rw [he,ac_zero,Complex.norm_real,Real.norm_of_nonneg (power_nn _ _)]
  exact (Real.mul_self_sqrt (power_nn _ _)).le

theorem project_max (hσ : Measurable σ) (hg : Measurable g)
    (hi : Integrable (fun x => ‖g x‖^2) m) (a : E) :
    ‖∫ t, ac m g (a+σ t) ∂ν‖ ≤ ‖∫ t, ac m g (σ t) ∂ν‖ := by
  have hz := (projected_pair (ν := ν) hσ hg hi 0).2
  simp only [zero_add] at hz
  rw [(projected_pair hσ hg hi a).2,hz]
  exact ac_max (project_measurable hσ hg) (projected_energy hσ hg hi) a

#print axioms projected_pair
#print axioms project_max
end Cyclic.Sharp.Overlap
