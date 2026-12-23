import OrdersDescentGelfand
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! Covariance of a compact orbit. Multiplication by the covariance turns
the orbit of translations into a norm-continuous family of operators. -/
noncomputable section
namespace Cyclic.Orders.Toral.Separation
open MeasureTheory InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (m : Measure X) [IsFiniteMeasure m]

theorem compact_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun f : C(X, E) => ∫ x, f x ∂m) := by
  have h : LipschitzWith ⟨m.real Set.univ, measureReal_nonneg⟩
      (fun f : C(X,E) => ∫ x, f x ∂m) := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm,
      ← integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), mul_comm]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
      fun x => (f - g).norm_coe_le_norm x)
  exact h.continuous

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
abbrev Operator (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

omit [CompleteSpace E] in
theorem continuous_rank {Y : Type} [TopologicalSpace Y] {f g : Y → E}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => rankOne ℂ (f y) (g y) := by
  simp only [rankOne_def']
  exact ((ContinuousLinearMap.toSpanSingletonLIE ℂ E).continuous.comp hf).clm_comp
    ((innerSL ℂ (E := E)).continuous.comp hg)

def cov (v : X → E) : Operator E := ∫ z, rankOne ℂ (v z) (v z) ∂m

variable {v : X → E}

omit [CompleteSpace E] in
theorem cov_int (hv : Continuous v) :
    Integrable (fun z => rankOne ℂ (v z) (v z)) m :=
  (continuous_rank hv hv).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem star_cov (hv : Continuous v) : star (cov m v) = cov m v := by
  let L : Operator E →L⋆[ℂ] Operator E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  change L (cov m v) = _
  unfold cov
  rw [← ContinuousLinearMap.integral_comp_commSL (by simp) L (cov_int m hv)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => adjoint_rankOne _ _)

theorem mul_cov (hv : Continuous v) (D : Operator E) :
    D * cov m v = ∫ z, rankOne ℂ (D (v z)) (v z) ∂m := by
  let L := ContinuousLinearMap.mul ℝ (Operator E) D
  change L (cov m v) = _
  unfold cov
  rw [← L.integral_comp_comm (cov_int m hv)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => comp_rankOne _ _ _)

theorem cov_mul (hv : Continuous v) (D : Operator E) :
    cov m v * D = ∫ z, rankOne ℂ (v z) (star D (v z)) ∂m := by
  let L := (ContinuousLinearMap.mul ℝ (Operator E)).flip D
  change L (cov m v) = _
  unfold cov
  rw [← L.integral_comp_comm (cov_int m hv)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => rankOne_comp _ _ _)

theorem cov_nonzero [m.IsOpenPosMeasure] (hv : Continuous v) (D : Operator E)
    {x : X} (hn : D (v x) ≠ 0) : D * cov m v ≠ 0 := by
  let w := D (v x)
  let b := star D w
  have hb : ⟪v x, b⟫_ℂ ≠ 0 := by
    rw [show b = ContinuousLinearMap.adjoint D w by rfl,
      ContinuousLinearMap.adjoint_inner_right]
    exact mt inner_self_eq_zero.mp hn
  have hh : Continuous (fun z => ‖⟪v z, b⟫_ℂ‖ ^ 2) := (hv.inner continuous_const).norm.pow _
  have hpos : 0 < ∫ z, ‖⟪v z, b⟫_ℂ‖ ^ 2 ∂m :=
    hh.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
      (fun _ => sq_nonneg _) (x := x) (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))
  have he : ⟪b, cov m v b⟫_ℂ = ((∫ z, ‖⟪v z, b⟫_ℂ‖^2 ∂m : ℝ) : ℂ) := by
    have hi : Integrable (fun z => rankOne ℂ (v z) (v z) b) m :=
      (ContinuousLinearMap.apply ℂ E b).integrable_comp (cov_int m hv)
    rw [cov, ContinuousLinearMap.integral_apply (cov_int m hv),
      ← integral_inner (𝕜 := ℂ) hi,
      ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change ⟪b, rankOne ℂ (v z) (v z) b⟫_ℂ = _
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm b (v z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  intro h
  have hb' : ⟪b, cov m v b⟫_ℂ = 0 := by
    change ⟪ContinuousLinearMap.adjoint D w, cov m v b⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪w, (D * cov m v) b⟫_ℂ = _
    simp [h]
  exact (Complex.ofReal_ne_zero.mpr hpos.ne') (he.symm.trans hb')

variable [AddCommGroup X] [IsTopologicalAddGroup X] [m.IsAddLeftInvariant]
  {u : X → Operator E}

theorem cov_comm (hv : Continuous v) (hs : ∀ z, star (u z) = u (-z))
    (ha : ∀ a z, u a (v z) = v (a+z)) (a : X) : u a * cov m v = cov m v * u a := by
  rw [mul_cov m hv, cov_mul m hv, hs]
  simp only [ha]
  rw [← integral_add_left_eq_self (fun z => rankOne ℂ (v z) (v (-a+z))) a]
  simp only [neg_add_cancel_left]

omit [m.IsAddLeftInvariant] in
theorem cont_cov (hv : Continuous v) (ha : ∀ a z, u a (v z) = v (a+z)) :
    Continuous fun z => u z * cov m v := by
  let F : C(X × X, Operator E) := ⟨fun p => rankOne ℂ (v (p.1+p.2)) (v p.2),
    continuous_rank (hv.comp (continuous_fst.add continuous_snd)) (hv.comp continuous_snd)⟩
  simp only [mul_cov m hv, ha]
  exact (compact_integral m).comp F.curry.continuous

#print axioms cov_nonzero
end Cyclic.Orders.Toral.Separation
end
