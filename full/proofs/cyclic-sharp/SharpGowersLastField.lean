import SharpGowersLastDefs
import SharpGowersSpectrumAverage

/-! Pointwise Plancherel and the first absolute bound on the cross wave. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}


def size (F : E → Torus r → ℂ) (x : E) := ∫ v, ‖F x v‖^2 ∂haar r
def envelope (F G : E → Torus r → ℂ) (x : E) := (size F x + size G x)/2
def cross (F G : E → Torus r → ℂ) (x : E) (i : Z r) :=
  mFourierCoeff (F x) i * conj (mFourierCoeff (G x) i)

namespace Field
variable (hF : Field m F)
include hF

theorem slice (x : E) : Measurable (F x) := hF.meas.of_uncurry_left

theorem memLp (x : E) : MemLp (F x) 2 (haar r) :=
  MemLp.of_bound (hF.slice x).aestronglyMeasurable 1 (Eventually.of_forall (hF.unit x))

theorem size_meas : Measurable (size F) :=
  (hF.meas.norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right.measurable

theorem size_le (x : E) : size F x ≤ 1 := by
  have hi := (memLp_two_iff_integrable_sq_norm (hF.slice x).aestronglyMeasurable).mp (hF.memLp x)
  apply le_trans (integral_mono hi (integrable_const (1:ℝ))
    (fun v => pow_le_one₀ (norm_nonneg _) (hF.unit x v)))
  simp

theorem power_sum (x : E) : HasSum (power F x) (size F x) := torus_parseval (hF.memLp x)

theorem weights : Weights m (power F) := by
  refine ⟨fun k => (Lifted.measurable_coeff hF.meas k).norm.pow_const (2:ℕ),
    fun _ _ => sq_nonneg _, fun x => (hF.power_sum x).summable, ?_, ?_, ?_⟩
  · intro x
    rw [(hF.power_sum x).tsum_eq]
    exact hF.size_le x
  · simp only [fun x => (hF.power_sum x).tsum_eq]
    exact hF.integrable
  · simp only [fun x => (hF.power_sum x).tsum_eq]
    exact hF.total

variable (hG : Field m G)
include hG

theorem wave_meas : Measurable (Function.uncurry (wave F G)) := by
  have hh : Measurable (fun z : (Torus r × E) × Torus r =>
      F z.1.2 z.2 * conj (G z.1.2 (z.2+z.1.1))) :=
    (hF.meas.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (continuous_star.measurable.comp (hG.meas.comp
        (measurable_fst.snd.prodMk (measurable_snd.add measurable_fst.fst))))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem envelope_meas : Measurable (envelope F G) :=
  (hF.size_meas.add hG.size_meas).div_const _

theorem envelope_int : Integrable (envelope F G) m :=
  (hF.integrable.add hG.integrable).div_const _

theorem envelope_le (x : E) : envelope F G x ≤ 1 := by
  unfold envelope
  linarith only [hF.size_le x,hG.size_le x]

theorem cross_bound (x : E) :
    Summable (fun i => ‖cross F G x i‖) ∧ (∑' i, ‖cross F G x i‖) ≤ envelope F G x := by
  have hs := ((hF.power_sum x).summable.add (hG.power_sum x).summable).div_const 2
  have he (i : Z r) : ‖cross F G x i‖ ≤ (power F x i + power G x i)/2 := by
    rw [cross,norm_mul,Complex.norm_conj,power,power]
    nlinarith only [sq_nonneg (‖mFourierCoeff (F x) i‖-‖mFourierCoeff (G x) i‖)]
  have hu := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hs
  refine ⟨hu,(hu.tsum_le_tsum he hs).trans_eq ?_⟩
  rw [tsum_div_const,(hF.power_sum x).summable.tsum_add (hG.power_sum x).summable,
    (hF.power_sum x).tsum_eq,(hG.power_sum x).tsum_eq]
  rfl

end Field
#print axioms Field.weights
#print axioms Field.cross_bound
end Cyclic.Sharp.Last
