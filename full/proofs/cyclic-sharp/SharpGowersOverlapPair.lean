import SharpGowersOverlapTotal
import Mathlib.MeasureTheory.Group.Prod

/-! Mixed correlation, the interchange of all three parameters and the
comparison with the nonnegative scalar functions for restriction. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}


def cross (m : Measure E) (K : E → E → ℂ) (B : Set E) (z : E) (q : E × E) :=
  SB m K B z q * conj (S m K z q)

def pairing (m : Measure E) (K : E → E → ℂ) (B : Set E) :=
  ∫ z, ∫ q, cross m K B z q ∂m.prod m ∂m

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

theorem cross_int_of_sq (hf : Measurable f) (hg : Measurable g)
    (hf' : Integrable (fun x => ‖f x‖^2) μ) (hg' : Integrable (fun x => ‖g x‖^2) μ) :
    Integrable (fun x => f x * conj (g x)) μ := by
  have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hf'
  have h2 : MemLp (fun x => conj (g x)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (f := fun x => conj (g x)) (continuous_star.measurable.comp hg).aestronglyMeasurable).mpr
      (by simp only [Complex.norm_conj]; exact hg')
  exact h1.integrable_mul h2

end

namespace Dominated
variable (h : Dominated m F K)
include h
variable [SFinite m] [m.IsAddLeftInvariant]

theorem pair_int (hB : MeasurableSet B) :
    Integrable (Function.uncurry (cross m K B)) (m.prod (m.prod m)) :=
  cross_int_of_sq (h.SB_measurable hB) h.S_measurable (h.SB_total hB).1 h.S_total.1

theorem pair_int_at (hB : MeasurableSet B) (z : E) : Integrable (cross m K B z) (m.prod m) :=
  cross_int_of_sq (h.SB_measurable hB).of_uncurry_left h.S_measurable.of_uncurry_left
    (h.SB_sq_int hB _) (h.S_sq_int _)

theorem scalar_int (hB : MeasurableSet B) : Integrable (fun z => sb m K B z * s m K z) m :=
  ((memLp_two_iff_integrable_sq (h.sb_measurable hB).aestronglyMeasurable).mpr
    (h.sb_total hB).1).integrable_mul
    ((memLp_two_iff_integrable_sq h.s_measurable.aestronglyMeasurable).mpr h.s_total.1)

theorem pair_Fubini (hB : MeasurableSet B) :
    pairing m K B = ∫ q, ∫ z, cross m K B z q ∂m ∂m.prod m :=
  integral_integral_swap (h.pair_int hB)

theorem pair_split (hB : MeasurableSet B) :
    pairing m K B = ∫ z, ∫ a, ∫ b, cross m K B z (a,b) ∂m ∂m ∂m :=
  integral_congr_ae (Eventually.of_forall fun z => integral_prod _ (h.pair_int_at hB z))

theorem pair_split_rev (hB : MeasurableSet B) :
    pairing m K B = ∫ a, ∫ b, ∫ z, cross m K B z (a,b) ∂m ∂m ∂m := by
  rw [h.pair_Fubini hB]
  exact integral_prod _ (h.pair_int hB).integral_prod_right

theorem pair_at (hB : MeasurableSet B) (z : E) :
    ‖∫ q, cross m K B z q ∂m.prod m‖ ≤ sb m K B z * s m K z := by
  apply le_trans (norm_integral_le_integral_norm _)
  simp only [cross,norm_mul,Complex.norm_conj]
  exact cs (h.SB_measurable hB).of_uncurry_left.norm h.S_measurable.of_uncurry_left.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (h.SB_sq_int hB z) (h.S_sq_int z)

theorem scalar_lower (hB : MeasurableSet B) :
    ‖pairing m K B‖ ≤ ∫ z, sb m K B z * s m K z ∂m := by
  apply le_trans (norm_integral_le_integral_norm _)
  exact integral_mono (h.pair_int hB).integral_prod_left.norm (h.scalar_int hB) (h.pair_at hB)

theorem S_fubini :
    (∫ z, s m K z ^ 2 ∂m) = ∫ q, ∫ z, ‖S m K z q‖^2 ∂m ∂m.prod m := by
  simp only [s_square]
  exact integral_integral_swap (f := fun z q => ‖S m K z q‖^2) h.S_total.1

theorem SB_fubini (hB : MeasurableSet B) :
    (∫ z, sb m K B z ^ 2 ∂m) = ∫ q, ∫ z, ‖SB m K B z q‖^2 ∂m ∂m.prod m := by
  simp only [sb_square]
  exact integral_integral_swap (f := fun z q => ‖SB m K B z q‖^2) (h.SB_total hB).1

end Dominated

#print axioms Dominated.pair_Fubini
#print axioms Dominated.scalar_lower
end Cyclic.Sharp.Overlap
