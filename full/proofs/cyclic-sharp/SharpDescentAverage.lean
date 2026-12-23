import SharpDescentLifts

/-! Averaging on a compact subgroup is contractive on bounded and
Lipschitz functions. Pairing against an invariant test commutes with
this averaging without any loss. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open MeasureTheory UnitAddTorus Finset
open scoped NNReal ComplexConjugate
set_option autoImplicit false

variable {d e : ℕ} {K : AddSubgroup (Torus d)} {μ : Measure K}
    {f g : Torus d → ℂ} {L : ℝ≥0}

def average (μ : Measure K) (f : Torus d → ℂ) (x : Torus d) : ℂ :=
  ∫ u : K, f (x + u.val) ∂μ

lemma average_invariant (μ : Measure K) [μ.IsAddLeftInvariant] (f : Torus d → ℂ)
    (x : Torus d) (a : K) : average μ f (x+a.val) = average μ f x := by
  simpa only [average,AddSubgroup.coe_add,add_assoc] using
    integral_add_left_eq_self (μ := μ) (fun u : K => f (x + u.val)) a

lemma average_eq (μ : Measure K) [μ.IsAddLeftInvariant] (f : Torus d → ℂ)
    {x y : Torus d} (h : x-y ∈ K) : average μ f x = average μ f y := by
  simpa only [add_sub_cancel] using average_invariant μ f y ⟨x-y,h⟩

variable [IsProbabilityMeasure μ]

lemma average_bdd (hb : ∀ x, ‖f x‖ ≤ 1) (x : Torus d) : ‖average μ f x‖ ≤ 1 := by
  unfold average
  apply le_trans (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (fun u : K => hb (x+u.val))))
  simp [Measure.real_def]

variable [CompactSpace K]

lemma average_lip (hf : LipschitzWith L f) : LipschitzWith L (average μ f) := by
  have hi (x : Torus d) : Integrable (fun u : K => f (x + u.val)) μ :=
    (hf.continuous.comp (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm_sub,average,average,← integral_sub (hi x) (hi y)]
  have h (u : K) : ‖f (x + u.val) - f (y + u.val)‖ ≤ L * dist x y := by
    rw [← dist_eq_norm_sub]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [dist_add_right])
  simpa [Measure.real_def] using
    norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)

theorem average_pair (hf : Continuous f) (hg : Continuous g)
    (hinv : ∀ x (a : K), g (x + a.val) = g x) :
    (∫ x, average μ f x * g x ∂haar d) = ∫ x, f x * g x ∂haar d := by
  have hc : Continuous (Function.uncurry (fun (x : Torus d) (u : K) => f (x+u.val) * g x)) :=
    (hf.comp (continuous_fst.add (continuous_subtype_val.comp continuous_snd))).mul
      (hg.comp continuous_fst)
  have he (u : K) : (∫ x, f (x+u.val) * g x ∂haar d) = ∫ x, f x * g x ∂haar d := by
    simpa only [hinv] using
      integral_add_right_eq_self (μ := haar d) (fun x => f x * g x) u.val
  simp only [average,← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  simp [he]

variable [μ.IsAddLeftInvariant]

theorem average_energy (hf : LipschitzWith L f) :
    (∫ x, f x * conj (average μ f x) ∂haar d) =
    ((∫ x, ‖average μ f x‖^2 ∂haar d : ℝ) : ℂ) := by
  have hc := (average_lip (μ := μ) hf).continuous
  have he := average_pair (μ := μ) hf.continuous (Complex.continuous_conj.comp hc)
    (fun x a => congrArg (starRingEnd ℂ) (average_invariant μ f x a))
  simp only [Function.comp_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    integral_complex_ofReal] at he
  exact he.symm

lemma kernel_compact (v : Fin e → Z d) : CompactSpace (project v).ker := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_eq (project_cont v) continuous_const).isCompact

lemma normalized (K : AddSubgroup (Torus d)) [CompactSpace K] :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.IsAddLeftInvariant := by
  let U := (⊤ : TopologicalSpace.PositiveCompacts K)
  refine ⟨Measure.addHaarMeasure U,isProbabilityMeasure_iff.mpr ?_,inferInstance⟩
  simpa only [U,TopologicalSpace.PositiveCompacts.coe_top] using
    (Measure.addHaarMeasure_self (K₀ := U))

#print axioms average_pair
#print axioms average_energy
#print axioms normalized

end Cyclic.Sharp.Readout
