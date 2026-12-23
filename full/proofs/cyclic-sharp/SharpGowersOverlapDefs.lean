import SharpShortRestriction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
Autocorrelations with two shifts in a possibly noncompact group. The
variable z is the parameter of a twisted derivative K z. A mask applies
to the base point and its z-translate only.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Overlap
set_option autoImplicit false

variable {E : Type} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
variable {m : Measure E} {F : E → ℂ} {K : E → E → ℂ} {B : Set E}

structure Dominated (m : Measure E) (F : E → ℂ) (K : E → E → ℂ) : Prop where
  measurable : Measurable F
  bound : ∀ x, ‖F x‖ ≤ 1
  integrable : Integrable (fun x => ‖F x‖^2) m
  mass : (∫ x, ‖F x‖^2 ∂m) ≤ 1
  kernel : Measurable (Function.uncurry K)
  majorized : ∀ z x, ‖K z x‖ ≤ ‖F x‖ * ‖F (x+z)‖

structure Conditions (m : Measure E) (F : E → ℂ) (K : E → E → ℂ) : Prop where
  measurable : Measurable F
  bound : ∀ x, ‖F x‖ ≤ 1
  integrable : Integrable (fun x => ‖F x‖^2) m
  mass : (∫ x, ‖F x‖^2 ∂m) ≤ 1
  kernel : Measurable (Function.uncurry K)
  modulus : ∀ z x, ‖K z x‖ = ‖F x‖ * ‖F (x+z)‖

omit [MeasurableAdd₂ E] in
theorem Conditions.dominated (h : Conditions m F K) : Dominated m F K :=
  ⟨h.measurable,h.bound,h.integrable,h.mass,h.kernel,fun z x => (h.modulus z x).le⟩

def corners (A G : E → ℂ) (q : E × E) (x : E) :=
  A x * conj (G (x+q.1)) * conj (G (x+q.2)) * G (x+q.1+q.2)

def raw (m : Measure E) (A G : E → ℂ) (q : E × E) : ℂ :=
  ∫ x, corners A G q x ∂m

def mask (K : E → E → ℂ) (B : Set E) (z : E) :=
  {x | x ∈ B ∧ x+z ∈ B}.indicator (K z)

def S (m : Measure E) (K : E → E → ℂ) (z : E) : E × E → ℂ := raw m (K z) (K z)
def SB (m : Measure E) (K : E → E → ℂ) (B : Set E) (z : E) : E × E → ℂ :=
  raw m (mask K B z) (K z)

def s (m : Measure E) (K : E → E → ℂ) (z : E) : ℝ :=
  Real.sqrt (∫ q, ‖S m K z q‖^2 ∂m.prod m)

def sb (m : Measure E) (K : E → E → ℂ) (B : Set E) (z : E) : ℝ :=
  Real.sqrt (∫ q, ‖SB m K B z q‖^2 ∂m.prod m)

variable {A G : E → ℂ}

theorem raw_measurable [SFinite m] (ha : Measurable A) (hg : Measurable G) :
    Measurable (raw m A G) := by
  have h : Measurable (Function.uncurry (corners A G)) := by
    unfold Function.uncurry corners; fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem joint_measurable [SFinite m] {A G : E → E → ℂ}
    (ha : Measurable (Function.uncurry A)) (hg : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (fun z => raw m (A z) (G z))) := by
  have h (v : (E × E × E) × E → E) (hv : Measurable v) :
      Measurable fun p : (E × E × E) × E => G p.1.1 (v p) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk hv)
  have hi : Measurable (fun p : (E × E × E) × E => corners (A p.1.1) (G p.1.1) p.1.2 p.2) := by
    unfold corners
    apply Measurable.mul
    · apply Measurable.mul
      · exact (ha.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (continuous_star.measurable.comp (h _ (by fun_prop)))
      · exact continuous_star.measurable.comp (h _ (by fun_prop))
    · apply h; fun_prop
  exact hi.stronglyMeasurable.integral_prod_right.measurable

theorem mask_measurable (hK : Measurable (Function.uncurry K)) (hB : MeasurableSet B) :
    Measurable (Function.uncurry (mask K B)) := by
  let T := {p : E × E | p.2 ∈ B ∧ p.2+p.1 ∈ B}
  have ht : MeasurableSet T := (measurable_snd hB).inter ((measurable_snd.add measurable_fst) hB)
  exact hK.indicator ht

variable [SFinite m]

theorem Dominated.S_measurable (h : Dominated m F K) :
    Measurable (Function.uncurry (S m K)) := joint_measurable h.kernel h.kernel

theorem Dominated.SB_measurable (h : Dominated m F K) (hB : MeasurableSet B) :
    Measurable (Function.uncurry (SB m K B)) :=
  joint_measurable (mask_measurable h.kernel hB) h.kernel

theorem Dominated.s_measurable (h : Dominated m F K) : Measurable (s m K) :=
  ((h.S_measurable.norm.pow_const 2).stronglyMeasurable.integral_prod_right.measurable).sqrt

theorem Dominated.sb_measurable (h : Dominated m F K) (hB : MeasurableSet B) :
    Measurable (sb m K B) :=
  (((h.SB_measurable hB).norm.pow_const 2).stronglyMeasurable.integral_prod_right.measurable).sqrt

end Cyclic.Sharp.Overlap
