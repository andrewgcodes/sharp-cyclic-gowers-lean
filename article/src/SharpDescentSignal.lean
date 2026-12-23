import SharpDescentSource

/-! The example is a finite sum of vertical characters on disjoint clock
cylinders. Any partial sum is still bounded by one, with L² energy at most
the total measure of the retained cylinders. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open MeasureTheory UnitAddTorus Finset
open scoped Classical
open Cyclic.DescentSharp (limit)
set_option autoImplicit false

variable {r b : ℕ}

def wave (t : Pair r b) : Torus (dim r) → ℂ := (tile t).indicator (mFourier (freq t))

def signal (A : Finset (Pair r b)) (x : Torus (dim r)) : ℂ := ∑ t ∈ A, wave t x

def exampleFn (r b : ℕ) : Torus (dim r) → ℂ := signal (univ : Finset (Pair r b))

lemma wave_meas (t : Pair r b) : Measurable (wave t) :=
  (mFourier _).continuous.measurable.indicator (arc_meas _ _ _)

lemma signal_meas (A : Finset (Pair r b)) : Measurable (signal A) :=
  A.measurable_sum (fun t _ => wave_meas t)

lemma wave_norm (t : Pair r b) (x : Torus (dim r)) : ‖wave t x‖ ≤ 1 := by
  unfold wave
  by_cases h : x ∈ tile t
  · rw [Set.indicator_of_mem h]
    exact ((mFourier _).norm_coe_le_norm _).trans_eq mFourier_norm
  · rw [Set.indicator_of_notMem h,norm_zero]; exact zero_le_one

lemma wave_L2 (t : Pair r b) : MemLp (wave t) 2 (haar (dim r)) :=
  MemLp.of_bound (wave_meas t).aestronglyMeasurable 1 (Filter.Eventually.of_forall (wave_norm t))

lemma signal_off {A : Finset (Pair r b)} {x : Torus (dim r)}
    (hx : ∀ t ∈ A, x ∉ tile t) : signal A x = 0 :=
  sum_eq_zero (fun t ht => Set.indicator_of_notMem (hx t ht) _)

lemma signal_on (hb : 0 < b) {A : Finset (Pair r b)} {x : Torus (dim r)}
    {t : Pair r b} (ht : t ∈ A) (hx : x ∈ tile t) : signal A x = mFourier (freq t) x := by
  unfold signal
  rw [sum_eq_single_of_mem t ht]
  · exact Set.indicator_of_mem hx _
  intro u _ h
  exact Set.indicator_of_notMem (fun hu => h (tile_unique hb hu hx)) _

lemma signal_norm (hb : 0 < b) (A : Finset (Pair r b)) (x : Torus (dim r)) :
    ‖signal A x‖ ≤ 1 := by
  by_cases h : ∃ t ∈ A, x ∈ tile t
  · obtain ⟨t,ht,hx⟩ := h
    rw [signal_on hb ht hx]
    exact ((mFourier _).norm_coe_le_norm _).trans_eq mFourier_norm
  · push Not at h
    rw [signal_off h,norm_zero]
    exact zero_le_one

lemma signal_L2 (hb : 0 < b) (A : Finset (Pair r b)) : MemLp (signal A) 2 (haar (dim r)) :=
  MemLp.of_bound (signal_meas A).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (signal_norm hb A))

theorem signal_energy (hb : 0 < b) (A : Finset (Pair r b)) :
    (∫ x, ‖signal A x‖ ^ 2 ∂haar (dim r)) ≤ (A.card:ℝ) * ((1/8) / (limit r b:ℝ)) := by
  let W := ⋃ t ∈ A, tile t
  have hm : MeasurableSet W := MeasurableSet.biUnion (countable_toSet A) (fun t _ => arc_meas _ _ t)
  have hs : (∫ x, ‖signal A x‖ ^ 2 ∂haar (dim r)) ≤ (haar (dim r)).real W := by
    rw [← integral_indicator_one hm]
    have hf : MemLp (signal A) ((2:ℕ) : ENNReal) (haar (dim r)) := by
      simpa using signal_L2 hb A
    apply integral_mono (hf.integrable_norm_pow (by norm_num))
      ((integrable_const (1:ℝ)).indicator hm)
    intro x
    dsimp only
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (signal_norm hb A x) 2
    · rw [Set.indicator_of_notMem hx,signal_off (A := A) (x := x) (by
          intro t ht hx'; exact hx (Set.mem_iUnion₂.mpr ⟨t,ht,hx'⟩))]
      simp
  refine hs.trans ((measureReal_biUnion_finset_le A tile).trans ?_)
  simp only [tile,arc_volume hb le_rfl (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1:ℝ)/8 ≤ 1),sum_const,nsmul_eq_mul,le_refl]

#print axioms signal_energy

end Cyclic.Sharp.Lower
