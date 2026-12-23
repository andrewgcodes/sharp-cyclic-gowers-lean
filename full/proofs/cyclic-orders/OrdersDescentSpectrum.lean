import OrdersQuotDefs
import SharpTorus
import Mathlib.Topology.UniformSpace.Dini
import SharpCoordModeRegular

/-! A single finite set of frequencies controls the Fourier tail
uniformly in the compact parameter, even after any spectral restriction. -/
noncomputable section
namespace Cyclic.Orders.Nil.Concentration
open MeasureTheory UnitAddTorus Finset Filter
open Cyclic.Sharp (Torus Z haar rationalMass rat)
open scoped Classical BigOperators
set_option autoImplicit false

variable {r : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [FirstCountableTopology X] (F : Torus r × X → ℂ)

def powerAt (k : Z r) (y : X) := ‖mFourierCoeff (fun z => F (z,y)) k‖^2

def total (y : X) := ∫ z, ‖F (z,y)‖^2 ∂haar r

def finiteMass (S : Finset (Z r)) (y : X) := ∑ k ∈ S, powerAt F k y

def restricted (B : Set (Z r)) (y : X) := ∑' k : B, powerAt F k.val y

variable (hc : Continuous F) (hb : ∀ z, ‖F z‖ ≤ 1)

include hc in
omit [T2Space X] [CompactSpace X] [FirstCountableTopology X] in
lemma parseval (y : X) : HasSum (fun k => powerAt F k y) (total F y) := by
  have hf : Continuous (fun z => F (z,y)) := hc.comp (continuous_id.prodMk continuous_const)
  exact Sharp.torus_parseval (hf.memLp_of_hasCompactSupport (.of_compactSpace _))

include hc in
lemma power_cont (k : Z r) : Continuous (powerAt F k) :=
  (Sharp.Vertical.continuous_coeff (f := fun y z => F (z,y))
    (hc.comp continuous_swap) k).norm.pow 2

include hc in
lemma finite_cont (S : Finset (Z r)) : Continuous (finiteMass F S) :=
  continuous_finsetSum _ (fun k _ => power_cont F hc k)

include hc in
lemma total_cont : Continuous (total F) := by
  have hh : Continuous (Function.uncurry fun y z => ‖F (z,y)‖^2) :=
    (hc.comp continuous_swap).norm.pow 2
  simpa only [Measure.restrict_univ,total] using!
    continuous_parametric_integral_of_continuous (μ := haar r) hh isCompact_univ

include hb in
omit [T2Space X] [CompactSpace X] [FirstCountableTopology X] [TopologicalSpace X] in
lemma total_le (y : X) : total F y ≤ 1 := by
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const 1) (Filter.Eventually.of_forall fun z =>
      pow_le_one₀ (norm_nonneg _) (hb (z,y)))).trans_eq (by simp)

include hc hb in
omit [T2Space X] [CompactSpace X] [FirstCountableTopology X] in
lemma finite_bound (S : Finset (Z r)) (y : X) : finiteMass F S y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun _ _ => sq_nonneg _, ((parseval F hc y).summable.sum_le_tsum S
    (fun _ _ => sq_nonneg _)).trans ((parseval F hc y).tsum_eq.le.trans (total_le F hb y))⟩

include hc in
theorem uniform_tail {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset (Z r), ∀ y, total F y - finiteMass F S y ≤ δ := by
  have hm : Monotone (finiteMass F) := fun _ _ h y =>
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)
  have hu := Monotone.tendstoUniformly_of_forall_tendsto (finite_cont F hc) hm
    (total_cont F hc) (fun y => (parseval F hc y))
  obtain ⟨S,hS⟩ := (Metric.tendstoUniformly_iff.mp hu _ hd).exists
  refine ⟨S,fun y => ?_⟩
  have h := hS y
  rw [Real.dist_eq] at h
  exact (le_abs_self _).trans h.le

include hc in
omit [T2Space X] [CompactSpace X] [FirstCountableTopology X] in
lemma finite_below (S : Finset (Z r)) (B : Set (Z r)) (y : X) :
    finiteMass F (S.filter (· ∈ B)) y ≤ restricted F B y := by
  have hs := (parseval F hc y).summable.subtype (· ∈ B)
  have hh := hs.sum_le_tsum (S.subtype (· ∈ B)) (fun _ _ => sq_nonneg _)
  have he := Finset.sum_subtype_eq_sum_filter (s := S) (p := fun k => k ∈ B)
    (fun k => powerAt F k y)
  exact he.ge.trans hh

include hc in
omit [T2Space X] [CompactSpace X] [FirstCountableTopology X] in
lemma restricted_tail (S : Finset (Z r)) (B : Set (Z r)) (y : X) :
    restricted F B y - finiteMass F (S.filter (· ∈ B)) y ≤
      total F y - finiteMass F S y := by
  have hh : restricted F B y + restricted F Bᶜ y = total F y :=
    ((parseval F hc y).summable.tsum_subtype_add_tsum_subtype_compl B).trans
      (parseval F hc y).tsum_eq
  have he : finiteMass F (S.filter (· ∈ B)) y + finiteMass F (S.filter (· ∈ Bᶜ)) y =
      finiteMass F S y := sum_filter_add_sum_filter_not S (· ∈ B) (fun i => powerAt F i y)
  rw [← hh, ← he]
  have hs := finite_below F hc S Bᶜ y
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hs)).trans_eq (by rw [sub_add_sub_comm]; congr! 5)

include hc hb in
lemma restricted_integrable [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (B : Set (Z r)) : Integrable (restricted F B) μ := by
  have hm : Measurable (restricted F B) := Measurable.tsum (f := fun k : B => powerAt F k.val)
    (fun k => (power_cont F hc k.val).measurable)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Eventually.of_forall fun y => ?_
  have hn : 0 ≤ restricted F B y := tsum_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hn]
  have h : restricted F B y + restricted F Bᶜ y = total F y :=
    ((parseval F hc y).summable.tsum_subtype_add_tsum_subtype_compl B).trans
      (parseval F hc y).tsum_eq
  exact (le_add_of_nonneg_right (show 0 ≤ restricted F Bᶜ y from tsum_nonneg fun _ => sq_nonneg _)).trans
    (h.le.trans (total_le F hb y))

#print axioms uniform_tail
#print axioms restricted_tail
end Cyclic.Orders.Nil.Concentration
end
