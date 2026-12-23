import SharpNetworkEuclidDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false

namespace QuadratureProof
variable {X I : Type} [MeasureSpace X]

/-- Integrate a finite step function exactly. Only the nonzero sample
values have to lie in the finite summation set. -/
theorem evaluate (s : Finset I) (k : X → I) (f : I → ℝ)
    {v : ℝ} (hv : 0 < v)
    (hc : ∀ i, MeasurableSet {x | k x = i} ∧ volume {x | k x = i} = ENNReal.ofReal (1/v))
    (hz : ∀ i, i ∉ s → f i = 0) :
    Integrable (fun x => f (k x)) ∧
    (∫ x, f (k x)) = (∑ i ∈ s, f i) / v := by
  let g (i : I) := {x | k x = i}.indicator (fun _ => f i)
  have h (i) (_ : i ∈ s) : Integrable (g i) := by
    apply (integrable_indicator_iff (hc i).1).mpr
    refine integrableOn_const ?_
    rw [(hc i).2]
    exact ENNReal.ofReal_ne_top
  have heq : (fun x => f (k x)) = (fun x => ∑ i ∈ s, g i x) := by
    funext x
    simp only [g,Set.indicator,Set.mem_ofPred_eq,Finset.sum_ite_eq]
    split
    · rfl
    · next h => exact hz _ h
  change Integrable (fun x => f (k x)) ∧ (∫ x, (fun y => f (k y)) x) = _
  rw [heq]
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ h,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hc i).1,setIntegral_const,Measure.real_def,(hc i).2,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,one_div,inv_mul_eq_div]

variable [NormedAddCommGroup X] [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]

omit [MeasureSpace X] [BorelSpace X] [ProperSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
lemma radius_bound {f : X → ℝ} (hs : HasCompactSupport f) :
    ∃ R : ℕ, ∀ x, f x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:X)).mp hs.isCompact.isBounded
  obtain ⟨R,hR⟩ := exists_nat_gt r
  refine ⟨R,fun x hx => ?_⟩
  have hh : dist x 0 ≤ r := hr (subset_tsupport f hx)
  rw [dist_zero_right] at hh
  exact hh.trans hR.le

theorem limit {f : X → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (s : ℕ → Finset I) (k : ℕ → X → I) (mesh : ℕ → I → X) (v : ℕ → ℝ)
    (hv : ∀ m, 0 < m → 0 < v m)
    (hc : ∀ m, 0 < m → ∀ i, MeasurableSet {x | k m x = i} ∧
      volume {x | k m x = i} = ENNReal.ofReal (1/v m))
    (hz : ∀ m, 0 < m → ∀ i, i ∉ s m → f (mesh m i) = 0)
    (hd : ∀ m, 0 < m → ∀ x, dist (mesh m (k m x)) x ≤ (1:ℝ)/m) :
    Tendsto (fun m => (∑ i ∈ s m, f (mesh m i)) / v m) atTop (𝓝 (∫ x, f x)) := by
  let F := fun m x => f (mesh m (k m x))
  have he (m) (hm : 0 < m) := evaluate (s m) (k m) (fun i => f (mesh m i)) (hv m hm)
    (hc m hm) (hz m hm)
  have hpos := eventually_gt_atTop (0:ℕ)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hf
  obtain ⟨R,hR⟩ := radius_bound hs
  let B := Metric.closedBall (0:X) ((R:ℝ)+1)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  refine Tendsto.congr' (f₁ := fun m => ∫ x, F m x)
    (hpos.mono fun m hm => (he m hm).2) ?_
  apply tendsto_integral_filter_of_dominated_convergence
    (B.indicator (fun _ => C)) (hpos.mono fun m hm => (he m hm).1.aestronglyMeasurable)
  · filter_upwards [hpos] with m hm
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact hC _
    rw [Set.indicator_of_notMem hx]
    have h : f (mesh m (k m x)) = 0 := by
      by_contra hne
      apply hx
      rw [Metric.mem_closedBall,dist_zero_right]
      have ht := (hd m hm x).trans (one_div_le_one_div_of_le zero_lt_one
        (by exact_mod_cast hm : (1:ℝ) ≤ m))
      rw [div_one,dist_comm] at ht
      have hu := dist_triangle x (mesh m (k m x)) 0
      rw [dist_zero_right,dist_zero_right] at hu
      linarith only [hu,ht,hR _ hne]
    simp only [h,norm_zero,le_rfl]
  · exact (integrable_indicator_iff hB).mpr (integrableOn_const
      (isCompact_closedBall _ _).measure_lt_top.ne)
  · refine ae_of_all _ fun x => (hf.tendsto x).comp ?_
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun _ => dist_nonneg)
      (hpos.mono fun m hm => hd m hm x)

#print axioms evaluate
#print axioms limit
end QuadratureProof

end Cyclic.Sharp.Euclid
end
