import SharpGowersLastWave
import SharpDenomLastIntegral

/-! Integrability and Fubini for the noncompact base. The integrable
majorant uses only three vertices of a parallelogram. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}

open Gowers (delta)

variable [AddCommGroup E]

def major (b : E → ℝ) (z : (E × E) × E) := b z.2 * b (z.2+z.1.1) * b (z.2+z.1.2)

def squareWave (F G : E → Torus r → ℂ) (w : Torus r) (z : (E × E) × E) :=
  delta z.1.1 (delta z.1.2 (wave F G w)) z.2

variable [MeasurableAdd₂ E]

theorem major_int [SigmaFinite m] [m.IsAddLeftInvariant] {b : E → ℝ}
    (hb : Measurable b) (hn : ∀ x, 0 ≤ b x) (hi : Integrable b m) :
    Integrable (major b) ((m.prod m).prod m) := by
  have hm : Measurable (major b) := by unfold major; fun_prop
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := major b) (Eventually.of_forall fun z =>
    mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _))]
  simp only [major, ENNReal.ofReal_mul (mul_nonneg (hn _) (hn _)), ENNReal.ofReal_mul (hn _)]
  rw [triple4 m hb.ennreal_ofReal hb.ennreal_ofReal hb.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

namespace Field
variable (hF : Field m F) (hG : Field m G)
include hF hG

theorem square_meas : Measurable (Function.uncurry (squareWave F G)) := by
  have hm := hF.wave_meas hG
  let w := Function.uncurry (wave F G)
  change Measurable (fun p : Torus r × (E × E) × E =>
    w (p.1,p.2.2) * conj (w (p.1,p.2.2+p.2.1.2)) *
    conj (w (p.1,p.2.2+p.2.1.1) * conj (w (p.1,p.2.2+p.2.1.1+p.2.1.2))))
  have hh : Measurable w := hm
  fun_prop

omit [MeasurableAdd₂ E] in
theorem major_wave (w : Torus r) (z : (E × E) × E) :
    ‖squareWave F G w z‖ ≤ major (envelope F G) z := by
  simp only [squareWave,delta,norm_mul,Complex.norm_conj]
  rw [← mul_assoc, mul_right_comm ‖wave F G w z.2‖]
  apply le_trans (mul_le_of_le_one_right (by positivity) (hF.wave_unit hG w _))
  exact mul_le_mul (mul_le_mul (hF.wave_bound hG w _) (hF.wave_bound hG w _) (norm_nonneg _)
    ((norm_nonneg _).trans (hF.wave_bound hG w _))) (hF.wave_bound hG w _) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans (hF.wave_bound hG w _))
      ((norm_nonneg _).trans (hF.wave_bound hG w _)))

variable [SigmaFinite m] [m.IsAddLeftInvariant]

theorem major_integrable : Integrable (major (envelope F G)) ((m.prod m).prod m) :=
  major_int (hF.envelope_meas hG) (fun x => (norm_nonneg _).trans (hF.wave_bound hG 0 x))
    (hF.envelope_int hG)

theorem square_int (w : Torus r) : Integrable (squareWave F G w) ((m.prod m).prod m) :=
  (hF.major_integrable hG).mono' ((hF.square_meas hG).of_uncurry_left.aestronglyMeasurable)
    (Eventually.of_forall (hF.major_wave hG w))

theorem square_joint : Integrable (Function.uncurry (squareWave F G))
    ((haar r).prod ((m.prod m).prod m)) :=
  ((hF.major_integrable hG).comp_snd (haar r)).mono' (hF.square_meas hG).aestronglyMeasurable
    (Eventually.of_forall fun p => hF.major_wave hG p.1 p.2)

theorem swap :
    (∫ w, ∫ q : E × E, ∫ x, delta q.1 (delta q.2 (wave F G w)) x ∂m ∂m.prod m ∂haar r) =
      ∫ z, ∫ w, squareWave F G w z ∂haar r ∂(m.prod m).prod m := by
  rw [← integral_integral_swap (hF.square_joint hG)]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    (integral_prod (squareWave F G w) (hF.square_int hG w)).symm)

end Field
#print axioms Field.square_joint
#print axioms Field.swap
end Cyclic.Sharp.Last
