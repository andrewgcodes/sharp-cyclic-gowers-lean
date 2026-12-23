import SharpDescentMask

/-! Absolute convergence and exchange with the horizontal integral.
Horizontal parameters can be any finite measure space. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false

variable {k d : ℕ} {X : Type} [MeasurableSpace X]

lemma coeff_measurable {g : X → Torus d → ℂ}
    (hg : Measurable (fun p : X × Torus d => g p.1 p.2)) (m : Z d) :
    Measurable (fun x => mFourierCoeff (g x) m) := by
  simp only [coeff_integral]
  have hm : Measurable (fun p : X × Torus d => mFourier (-m) p.2 * g p.1 p.2) :=
    ((mFourier (-m)).continuous.measurable.comp measurable_snd).mul hg
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma coeff_bounded {g : Torus d → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (m : Z d) :
    ‖mFourierCoeff g m‖ ≤ 1 := by
  rw [coeff_integral]
  have h (x : Torus d) : ‖mFourier (-m) x * g x‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (((mFourier _).norm_coe_le_norm x).trans_eq mFourier_norm)
      (norm_nonneg _) (hg x)
  simpa [Measure.real_def] using
    norm_integral_le_of_norm_le_const (μ := haar d) (Filter.Eventually.of_forall h)

variable {f : X → Vtx → Torus d → ℂ}
    (hf : ∀ w, Measurable (fun p : X × Torus d => f p.1 w p.2))
    (hb : ∀ x w z, ‖f x w z‖ ≤ 1)

include hf in
lemma modes_measurable (q : Vtx → Z d) : Measurable (fun x => modes (f x) q) :=
  weight_measurable (g := fun x w => mFourierCoeff (f x w) (q w))
    (fun w => coeff_measurable (g := fun x => f x w) (hf w) _)

include hf in
lemma maskIntegral_measurable (k : ℕ) : Measurable (fun x => maskIntegral k (f x)) := by
  have h (w : Vtx) : Measurable (fun p : X × Mask k d => f p.1 w (mask p.2 w)) :=
    (hf w).comp (measurable_fst.prodMk ((mask_continuous w).measurable.comp measurable_snd))
  have he := weight_measurable (g := fun p : X × Mask k d =>
    fun w => f p.1 w (mask p.2 w)) h
  exact he.stronglyMeasurable.integral_prod_right'.measurable

include hf hb in
lemma unit_at (x : X) : UnitFamily (f x) :=
  ⟨fun w => (hf w).comp measurable_prodMk_left,hb x⟩

variable {μ : Measure X} [IsFiniteMeasure μ]

include hf hb in
lemma modes_integrable (q : Vtx → Z d) : Integrable (fun x => modes (f x) q) μ :=
  Integrable.of_bound (modes_measurable hf q).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => weight_bound _ (fun w => coeff_bounded (hb x w) _))

include hf hb in
theorem integrated_absolute (hk : 2 ≤ k) :
    Summable (fun q : Labels k d => ∫ x, ‖modes (f x) q.val‖ ∂μ) := by
  apply summable_of_sum_le (c := ∫ _ : X, (1:ℝ) ∂μ)
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro S
  have hi (q : Labels k d) : Integrable (fun x => ‖modes (f x) q.val‖) μ :=
    (modes_integrable hf hb _).norm
  rw [← integral_finsetSum _ (fun q _ => hi q)]
  exact integral_mono (integrable_finsetSum S (fun q _ => hi q)) (integrable_const _)
    (fun x => total_bound hk (unit_at hf hb x) S)

include hf hb in
theorem mask_measure (hk : 2 ≤ k) :
    HasSum (fun q : Labels k d => ∫ x, modes (f x) q.val ∂μ)
      (∫ x, maskIntegral k (f x) ∂μ) := by
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun q : Labels k d => fun x => modes (f x) q.val)
    (fun q => modes_integrable (μ := μ) hf hb q.val) (integrated_absolute hf hb hk)
  have he (x : X) : (∑' q : Labels k d, modes (f x) q.val) = maskIntegral k (f x) :=
    (mask_hasSum hk (unit_at hf hb x)).tsum_eq
  simp only [he] at h
  exact h

include hf hb in
theorem mask_three_measure :
    HasSum (fun m : Z d => ∫ x, modes (f x) (fun _ => m) ∂μ)
      (∫ x, maskIntegral 3 (f x) ∂μ) :=
  ((constantLabels d).hasSum_iff (f := fun q : Labels 3 d => ∫ x, modes (f x) q.val ∂μ)).mpr
    (mask_measure (μ := μ) (f := f) hf hb (by decide : 2 ≤ 3))

include hf hb in
theorem mask_two_measure :
    HasSum (fun q : AffineLabels d => ∫ x, modes (f x) q.val ∂μ)
      (∫ x, maskIntegral 2 (f x) ∂μ) :=
  ((affineLabels d).hasSum_iff (f := fun q : Labels 2 d => ∫ x, modes (f x) q.val ∂μ)).mpr
    (mask_measure (μ := μ) (f := f) hf hb le_rfl)

abbrev Directions (d : ℕ) := (Fin 4 → Z d) × Z d

def affine_equiv (d : ℕ) : Directions d ≃ AffineLabels d where
  toFun p := ⟨Gowers.vertex p.1 p.2,Gowers.vertex_affine _ _⟩
  invFun q := (fun i => q.val {i} - q.val ∅,q.val ∅)
  left_inv p := by
    apply Prod.ext
    · funext i; simp
    · simp
  right_inv q := Subtype.ext q.property.recover

include hf hb in
theorem mask_two_directions :
    HasSum (fun p : Directions d => ∫ x, modes (f x) (Gowers.vertex p.1 p.2) ∂μ)
      (∫ x, maskIntegral 2 (f x) ∂μ) :=
  ((affine_equiv d).hasSum_iff (f := fun q : AffineLabels d => ∫ x, modes (f x) q.val ∂μ)).mpr
    (mask_two_measure (μ := μ) (f := f) hf hb)

#print axioms integrated_absolute
#print axioms mask_three_measure
#print axioms mask_two_measure
#print axioms mask_two_directions

end Cyclic.Sharp.Vertical
