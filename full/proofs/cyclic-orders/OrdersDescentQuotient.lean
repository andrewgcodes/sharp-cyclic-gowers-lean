import OrdersDescentDual
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! A continuous map to a torus defined by independent characters is
surjective. Its pushforward has all nonconstant Fourier coefficients zero. -/
noncomputable section
namespace Cyclic.Orders.Toral.Dual
open MeasureTheory Sharp Finset UnitAddTorus
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] {d : ℕ}

theorem ext_integrals (μ ν : Measure (Torus d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : Z d, (∫ x, mFourier k x ∂μ) = ∫ x, mFourier k x ∂ν) :
    μ = ν := by
  let T : Set C(Torus d, ℂ) := {f | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have hc : IsClosed T := isClosed_eq (Separation.compact_integral μ) (Separation.compact_integral ν)
  have hi (m : Measure (Torus d)) [IsFiniteMeasure m] (f : C(Torus d, ℂ)) :
      Integrable f m := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : (Submodule.span ℂ (Set.range (mFourier (d := Fin d))) : Set C(Torus d,ℂ)) ⊆ T := by
    intro f hf
    change f ∈ Submodule.span ℂ (Set.range mFourier) at hf
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ν
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨k, rfl⟩ := hf; exact h k
    | zero => simp
    | add f g _ _ ihf ihg =>
      simp only [ContinuousMap.add_apply, integral_add (hi μ f) (hi μ g),
        integral_add (hi ν f) (hi ν g), ihf, ihg]
    | smul a f _ ih => simp only [ContinuousMap.smul_apply, integral_smul, ih]
  have ht : ∀ f : C(Torus d, ℂ), f ∈ T := by
    intro f
    refine closure_minimal hs hc ?_
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Torus d, ℂ) := ⟨fun x => f x, by fun_prop⟩
  have he : (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν := ht g
  rwa [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at he

def Total (π : X →ₜ+ Torus d) : Prop :=
  ∀ k : Z d, k ≠ 0 → ∃ x, mFourier k (π x) ≠ 1

theorem total_of_surj (π : X →ₜ+ Torus d) (hs : Function.Surjective π) : Total π := by
  intro k hk
  obtain ⟨N, hN⟩ := detect hk
  obtain ⟨g, hg⟩ := hN (N+1) (Nat.le_succ _)
  obtain ⟨x, hx⟩ := hs (embed _ _ g)
  exact ⟨x, by rwa [hx]⟩

variable [IsTopologicalAddGroup X]

theorem push [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m]
    [m.IsAddLeftInvariant] {π : X →ₜ+ Torus d} (h : Total π) :
    MeasurePreserving π m (haar d) := by
  have hp : Measurable π := π.continuous.measurable
  refine ⟨hp, ext_integrals _ _ ?_⟩
  intro k
  rw [integral_map hp.aemeasurable (mFourier k).continuous.aestronglyMeasurable,
    torus_integral_char]
  split
  next hk => simp [hk, mFourier_zero]
  next hk =>
    obtain ⟨x,hx⟩ := h k hk
    exact haar_char_zero m _ (fun a b => by rw [map_add, torus_char_add]) hx

theorem eval_surj [CompactSpace X] {a : Fin d → chars X} (ha : LinearIndependent ℤ a) :
    Function.Surjective (evalMap a) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts X := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let m := Measure.addHaarMeasure K
  have : IsProbabilityMeasure m := ⟨Measure.addHaarMeasure_self (K₀ := K)⟩
  have hp := push m (π := evalMap a) (fun _ => detects ha)
  intro y
  by_contra hy
  have ho : IsOpen (Set.range (evalMap a))ᶜ :=
    (isCompact_range (evalMap a).continuous).isClosed.isOpen_compl
  have he := hp.measure_preimage ho.measurableSet.nullMeasurableSet
  have hpos := ho.measure_pos (haar d) ⟨y,hy⟩
  rw [← he, Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty] at hpos
  exact (lt_irrefl _) hpos

#print axioms push
#print axioms eval_surj

end Cyclic.Orders.Toral.Dual
end
