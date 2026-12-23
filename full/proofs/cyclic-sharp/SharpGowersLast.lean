import SharpGowersLastPoint
import SharpGowersLastIntegral

/-! The final noncompact fibre estimate. The real averaged square of
the wave is bounded by one diagonal energy with constant one. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}

open Gowers (delta)

variable [AddCommGroup E] [MeasurableAdd₂ E] [SigmaFinite m] [m.IsAddLeftInvariant]

theorem energy_eq {p : E → Z r → ℝ} (hp : Weights m p) :
    energy m p = ∫ z, Function.uncurry (density p) z ∂(m.prod m).prod m :=
  (integral_prod _ hp.density_integrable).symm

omit [SigmaFinite m] [m.IsAddLeftInvariant] in
theorem energy_translate {p p' : E → Z r → ℝ} (m : Measure E) [m.IsAddLeftInvariant]
    (y : E) (he : ∀ x k, p' x k = p (x+y) k) :
    energy m p' = energy m p := by
  have hd (q : E × E) (x : E) : density p' q x = density p q (y+x) := by
    simp only [density,he,add_comm _ y,add_assoc]
  unfold energy
  simp only [hd]
  exact integral_congr_ae (Eventually.of_forall fun q => integral_add_left_eq_self (density p q) y)

theorem wave_mixed_le (hF : Field m F) (hG : Field m G) :
    (∫ w, ∫ q : E × E, ∫ x, delta q.1 (delta q.2 (wave F G w)) x ∂m ∂m.prod m ∂haar r).re ≤
      (energy m (power F) + energy m (power G))/2 := by
  have hi := (hF.square_joint hG).integral_prod_right
  have hf := hF.weights.density_integrable
  have hg := hG.weights.density_integrable
  rw [hF.swap hG,energy_eq hF.weights,energy_eq hG.weights,← integral_add hf hg,← integral_div]
  apply le_trans (integral_re hi).symm.le
  exact integral_mono hi.re ((hf.add hg).div_const _) (fun z => pointwise hF hG z.1 z.2)

theorem wave_le (hF : Field m F) (hG : Field m G) (y : E)
    (he : ∀ x k, power G x k = power F (x+y) k) :
    (∫ w, ∫ q : E × E, ∫ x, delta q.1 (delta q.2 (wave F G w)) x ∂m ∂m.prod m ∂haar r).re ≤
      energy m (power F) := by
  apply le_trans (wave_mixed_le hF hG)
  rw [energy_translate m y he]
  exact (add_self_div_two _).le

#print axioms wave_mixed_le
#print axioms wave_le
end Cyclic.Sharp.Last
