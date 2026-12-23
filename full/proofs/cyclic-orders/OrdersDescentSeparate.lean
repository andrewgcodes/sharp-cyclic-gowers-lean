import OrdersDescentAverage
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.UrysohnsLemma

/-! Continuous circle-valued characters separate points of a compact Hausdorff
abelian group. We use translations on L² of Haar measure and one continuous orbit. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory InnerProductSpace
open scoped Classical InnerProductSpace
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]

namespace Separation
variable [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddLeftInvariant]

def shift (z : X) : Operator (Lp ℂ 2 m) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left m z)).toContinuousLinearMap

theorem shift_zero : shift m 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving _ (measurePreserving_add_left m 0) f = f
  simp only [zero_add]
  exact Lp.compMeasurePreserving_id_apply f

theorem shift_add (a b : X) : shift m (a+b) = shift m a * shift m b := by
  apply ContinuousLinearMap.ext
  intro f
  change Lp.compMeasurePreserving _ (measurePreserving_add_left m (a+b)) f =
    Lp.compMeasurePreserving _ (measurePreserving_add_left m a)
      (Lp.compMeasurePreserving _ (measurePreserving_add_left m b) f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  have h : (fun x => (a+b)+x) = (fun y => b+y) ∘ (fun z => a+z) := by
    funext x; simp only [Function.comp_apply]; abel
  congr 2

theorem shift_star (a : X) : star (shift m a) = shift m (-a) := by
  apply ContinuousLinearMap.ext
  intro f
  refine ext_inner_right ℂ fun g => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have he (u v : Lp ℂ 2 m) : ⟪shift m a u, shift m a v⟫_ℂ = ⟪u,v⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_left m a)).inner_map_map u v
  rw [← he (shift m (-a) f) g, ← mul_apply_eq_comp, ← shift_add,
    add_neg_cancel, shift_zero, one_apply_eq_self]

variable [CompactSpace X] [T2Space X] [IsFiniteMeasure m] [m.IsOpenPosMeasure]

def orbit (f : C(X, ℂ)) : C(X, Lp ℂ 2 m) :=
  let F : C(X × X, ℂ) := ⟨fun p => f (p.1 + p.2), f.continuous.comp (continuous_fst.add continuous_snd)⟩
  ⟨fun x => ContinuousMap.toLp 2 m ℂ (F.curry x),
    (ContinuousMap.toLp 2 m ℂ).continuous.comp F.curry.continuous⟩

omit [T2Space X] [m.IsOpenPosMeasure] in
theorem shift_orbit (f : C(X,ℂ)) (a z : X) : shift m a (orbit m f z) = orbit m f (a+z) := by
  change Lp.compMeasurePreserving _ (measurePreserving_add_left m a)
    (ContinuousMap.toLp 2 m ℂ (⟨fun y => f (z+y), by fun_prop⟩ : C(X, ℂ))) =
    ContinuousMap.toLp 2 m ℂ (⟨fun y => f (a+z+y), by fun_prop⟩ : C(X, ℂ))
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ _).trans (Filter.EventuallyEq.trans ?_
    (ContinuousMap.coeFn_toLp m _).symm)
  refine ((measurePreserving_add_left m a).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp m _)).trans ?_
  filter_upwards with y
  change f (z+(a+y)) = f (a+z+y)
  congr 1
  abel

include m in
theorem separate_m {x y : X} (hne : x ≠ y) : ∃ χ : chars X, χ x ≠ χ y := by
  obtain ⟨g,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y)) (Set.disjoint_singleton.mpr hne)
  let f : C(X,ℂ) := ⟨fun z => g z, by fun_prop⟩
  have hf : f x ≠ f y := by
    change ((g x : ℝ) : ℂ) ≠ (g y : ℝ)
    rw [show g x = 0 from hx (Set.mem_singleton _), show g y = 1 from hy (Set.mem_singleton _)]
    norm_num
  let v := orbit m f
  have hv : v x ≠ v y := by
    intro he
    have hh := ContinuousMap.toLp_injective m he
    exact hf (by simpa [v, orbit] using DFunLike.congr_fun hh 0)
  have hD : (shift m x - shift m y) (v 0) ≠ 0 := by
    simp only [sub_apply, v, shift_orbit, add_zero, sub_ne_zero]
    exact hv
  refine spectral (shift m) (cov m v) (shift_zero m) (shift_add m) (shift_star m)
    (star_cov m v.continuous) (cov_comm m v.continuous (shift_star m) (shift_orbit m f))
    (cont_cov m v.continuous (shift_orbit m f)) ?_
  exact fun he => cov_nonzero m v.continuous _ hD (by rw [sub_mul, he, sub_self])

end Separation

theorem chars_separate [CompactSpace X] [T2Space X] {x y : X} (hne : x ≠ y) :
    ∃ χ : chars X, χ x ≠ χ y := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact Separation.separate_m (Measure.addHaar : Measure X) hne

#print axioms chars_separate
end Cyclic.Orders.Toral
end
