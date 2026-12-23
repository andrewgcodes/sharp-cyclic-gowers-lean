import SharpShortBessel

/-! Haar cubes: the marginal at every vertex is Haar. Telescoping
therefore gives an L¹ perturbation estimate without a dimension factor. -/

noncomputable section
namespace Cyclic.Sharp
open MeasureTheory Finset
open scoped ComplexConjugate
set_option autoImplicit false
variable {k d : ℕ}

instance steps_haar (k d : ℕ) : Measure.IsAddHaarMeasure (steps k d) :=
  Measure.pi.isAddHaarMeasure (fun _ : Fin k => haar d)

abbrev CubeArgs (k d : ℕ) := (Fin k → Torus d) × Torus d
abbrev cubeMeasure (k d : ℕ) : Measure (CubeArgs k d) := (steps k d).prod (haar d)

instance cube_haar (k d : ℕ) : Measure.IsAddHaarMeasure (cubeMeasure k d) :=
  Measure.prod.instIsAddHaarMeasure (steps k d) (haar d)

def cubeFn (k : ℕ) (f : Torus d → ℂ) (z : CubeArgs k d) :=
  Gowers.cube (fun _ : Finset (Fin k) => f) z.1 z.2

lemma vertex_continuous (w : Finset (Fin k)) :
    Continuous (fun z : CubeArgs k d => Gowers.vertex z.1 z.2 w) := by
  unfold Gowers.vertex
  exact continuous_snd.add (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp continuous_fst))

lemma cubeFn_measurable {f : Torus d → ℂ} (hf : Measurable f) (k : ℕ) :
    Measurable (cubeFn k f) := by
  unfold cubeFn Gowers.cube
  apply Finset.measurable_prod
  intro w _
  have hw := hf.comp (vertex_continuous (d := d) w).measurable
  unfold Gowers.twist
  split
  · exact hw
  · exact Complex.continuous_conj.measurable.comp hw

lemma cubeFn_bound {f : Torus d → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) (z : CubeArgs k d) :
    ‖cubeFn k f z‖ ≤ 1 := by
  rw [cubeFn,Gowers.cube,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => by rw [Gowers.norm_twist]; exact h _)

lemma cubeFn_integrable {f : Torus d → ℂ} (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ 1)
    (k : ℕ) : Integrable (cubeFn k f) (cubeMeasure k d) :=
  Integrable.of_bound (cubeFn_measurable hf k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (cubeFn_bound h))

lemma torusAvg_prod {f : Torus d → ℂ} (k : ℕ) (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ 1) :
    torusAvg k f = ∫ z, cubeFn k f z ∂cubeMeasure k d :=
  (integral_prod _ (cubeFn_integrable hf h k)).symm

lemma prod_dist {ι : Type} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b i * ∏ j ∈ s, a j) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_prod]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => ha j)))
      ((mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih)

lemma cubeFn_dist {f g : Torus d → ℂ} (h₁ : ∀ x, ‖f x‖ ≤ 1) (h₂ : ∀ x, ‖g x‖ ≤ 1)
    (z : CubeArgs k d) :
    ‖cubeFn k f z - cubeFn k g z‖ ≤
      ∑ w : Finset (Fin k), ‖f (Gowers.vertex z.1 z.2 w) - g (Gowers.vertex z.1 z.2 w)‖ := by
  unfold cubeFn Gowers.cube
  apply le_trans (prod_dist _ _ _
    (fun _ => by rw [Gowers.norm_twist]; exact h₁ _)
    (fun _ => by rw [Gowers.norm_twist]; exact h₂ _))
  apply sum_le_sum
  intro w _
  unfold Gowers.twist
  split
  · exact le_rfl
  · rw [← map_sub,Complex.norm_conj]

theorem torusAvg_dist (k : ℕ) (f g : Torus d → ℂ) (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ x, ‖f x‖ ≤ 1) (h₂ : ∀ x, ‖g x‖ ≤ 1) :
    ‖torusAvg k f - torusAvg k g‖ ≤ (2:ℝ)^k * ∫ x, ‖f x - g x‖ ∂haar d := by
  let u := fun (w : Finset (Fin k)) (z : CubeArgs k d) =>
    ‖f (Gowers.vertex z.1 z.2 w) - g (Gowers.vertex z.1 z.2 w)‖
  have hu (w) : Integrable (u w) (cubeMeasure k d) := by
    have hm := (vertex_continuous (d := d) w).measurable
    apply Integrable.of_bound ((hf.comp hm).sub (hg.comp hm)).norm.aestronglyMeasurable 2
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans ((add_le_add (h₁ _) (h₂ _)).trans_eq (by norm_num))
  have he (w) : (∫ z, u w z ∂cubeMeasure k d) = ∫ x, ‖f x-g x‖ ∂haar d := by
    rw [integral_prod _ (hu w)]
    have hshift (h : Fin k → Torus d) :
        (∫ x, u w (h,x) ∂haar d) = ∫ x, ‖f x-g x‖ ∂haar d :=
      integral_add_right_eq_self (fun x => ‖f x - g x‖) (∑ i ∈ w, h i)
    simp_rw [hshift]
    simp
  rw [torusAvg_prod k hf h₁,torusAvg_prod k hg h₂,
    ← integral_sub (cubeFn_integrable hf h₁ k) (cubeFn_integrable hg h₂ k)]
  refine (norm_integral_le_of_norm_le
    (integrable_finsetSum univ (fun w _ => hu w)) (Filter.Eventually.of_forall
      (cubeFn_dist h₁ h₂))).trans_eq ?_
  rw [integral_finsetSum _ (fun w _ => hu w)]
  simp [he]

#print axioms torusAvg_dist
end Cyclic.Sharp
end
