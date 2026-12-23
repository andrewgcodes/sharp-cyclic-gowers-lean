import SharpGowersHolder

/-! Young's inequality with the exponents needed for a pair of opposite
faces. The dimension and the auxiliary boundedness constants do not
enter the estimate. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {f g : Torus d → ℂ}

def moment16 (f : Torus d → ℂ) : ℝ := ∫ x, ‖f x‖^((16:ℝ)/5) ∂haar d

def pairSize (f g : Torus d → ℂ) (h : Torus d) : ℝ :=
  ∫ x, ‖f x‖^2 * ‖g (x+h)‖^2 ∂haar d

structure Nice (f : Torus d → ℂ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem moment16_nn (f : Torus d → ℂ) : 0 ≤ moment16 f :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

theorem pairSize_nn (f g : Torus d → ℂ) (h : Torus d) : 0 ≤ pairSize f g h :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Nice.shift (hg : Nice g) (h : Torus d) : Nice (fun x => g (x+h)) := by
  obtain ⟨C,hC⟩ := hg.bound
  exact ⟨hg.meas.comp (measurable_id.add measurable_const),C,fun _ => hC _⟩

theorem Nice.int_pow (hf : Nice f) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => ‖f x‖^r) (haar d) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine Integrable.of_bound (hf.meas.norm.pow_const _).aestronglyMeasurable
    (C^r) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hC x) hr

theorem Nice.product (hf : Nice f) (hg : Nice g) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x => ‖f x‖^r * ‖g x‖^r) (haar d) := by
  obtain ⟨C,hC⟩ := hg.bound
  refine (hf.int_pow hr).mul_bdd (c := C^r) (hg.meas.norm.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hC x) hr

theorem Nice.double (hf : Nice f) (hg : Nice g) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (Function.uncurry (fun (h x : Torus d) => ‖f x‖^r * ‖g (x+h)‖^r))
      ((haar d).prod (haar d)) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  have hfm := hf.meas
  have hgm := hg.meas
  refine Integrable.of_bound (show Measurable _ by unfold Function.uncurry; fun_prop).aestronglyMeasurable
    (C^r * D^r) (Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry]
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hC _) hr)
    (Real.rpow_le_rpow (norm_nonneg _) (hD _) hr) (by positivity)
    (Real.rpow_nonneg ((norm_nonneg _).trans (hC 0)) _)

theorem Young_point (hf : Nice f) (hg : Nice g) (h : Torus d) :
    pairSize f g h ^ 4 ≤
      (∫ x, ‖f x‖^((16:ℝ)/5) * ‖g (x+h)‖^((16:ℝ)/5) ∂haar d) *
      moment16 f ^ ((3:ℝ)/2) * moment16 g ^ ((3:ℝ)/2) := by
  let F := fun x => ‖f x‖^((16:ℝ)/5)
  let G := fun x => ‖g (x+h)‖^((16:ℝ)/5)
  have hf0 (x) : 0 ≤ F x := by unfold F; positivity
  have hg0 (x) : 0 ≤ G x := by unfold G; positivity
  have hr : 0 ≤ (16:ℝ)/5 := by norm_num
  have he := triple_holder (μ := haar d) (fun x => F x * G x) F G
    (fun x => mul_nonneg (hf0 x) (hg0 x)) hf0 hg0 (hf.product (hg.shift h) hr)
    (hf.int_pow hr) ((hg.shift h).int_pow hr) (fun x => ‖f x‖^2 * ‖g (x+h)‖^2)
    (fun _ => by positivity) (fun x => (split_power (norm_nonneg _) (norm_nonneg _)).le)
  apply le_trans (pow_le_pow_left₀ (pairSize_nn _ _ _) he 4)
  have hgt : (∫ x, G x ∂haar d) = moment16 g :=
    integral_add_right_eq_self (fun x => ‖g x‖^((16:ℝ)/5)) h
  rw [hgt, fourth_power (integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x))
    (integral_nonneg hf0) (moment16_nn _)]
  exact le_rfl

theorem pairSize_int (hf : Nice f) (hg : Nice g) :
    Integrable (fun h => pairSize f g h ^ 4) (haar d) := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  have hi := (hf.double hg (by norm_num : (0:ℝ) ≤ 2)).integral_prod_left
  simp only [Function.uncurry, Real.rpow_two] at hi
  have he (h : Torus d) : pairSize f g h ≤ C^2 * D^2 := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply le_trans (norm_integral_le_of_norm_le_const (C := C^2 * D^2) ?_)
    · simp
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hD _) 2) (sq_nonneg _) (sq_nonneg _)
  refine Integrable.of_bound (hi.aemeasurable.pow_const 4).aestronglyMeasurable ((C^2*D^2)^4)
    (Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (pairSize_nn _ _ _) (he _) _

theorem young (hf : Nice f) (hg : Nice g) :
    (∫ h, pairSize f g h ^ 4 ∂haar d) ≤
      (moment16 f)^((5:ℝ)/2) * (moment16 g)^((5:ℝ)/2) := by
  have hi := hf.double hg (by norm_num : (0:ℝ) ≤ 16/5)
  let a := moment16 f
  let b := moment16 g
  have ha : 0 ≤ a := moment16_nn f
  have hb : 0 ≤ b := moment16_nn g
  apply le_trans (integral_mono (pairSize_int hf hg)
    ((hi.integral_prod_left.mul_const (a^((3:ℝ)/2))).mul_const (b^((3:ℝ)/2)))
    (Young_point hf hg))
  simp only [Function.uncurry, integral_mul_const]
  rw [integral_integral_swap hi]
  have he (x : Torus d) : (∫ t, ‖g (x+t)‖^((16:ℝ)/5) ∂haar d) = b :=
    integral_add_left_eq_self (fun z => ‖g z‖^((16:ℝ)/5)) x
  simp only [integral_const_mul, he, integral_mul_const]
  change a * b * a^((3:ℝ)/2) * b^((3:ℝ)/2) ≤ a^((5:ℝ)/2) * b^((5:ℝ)/2)
  rw [show (5:ℝ)/2 = 1 + 3/2 by norm_num, Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
    Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num),Real.rpow_one,Real.rpow_one]
  exact le_of_eq (by ring)

#print axioms young
end Cyclic.Sharp.Twist
