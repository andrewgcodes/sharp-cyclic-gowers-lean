import SharpGowersLastVertex

/-! Frequency-by-frequency Cauchy--Schwarz. A translated field incurs
no loss when the two diagonal terms are subsequently integrated. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}


variable [AddCommGroup E]
open Gowers (delta)

def triplet (p : E → Z r → ℝ) (q : E × E) (x : E) (i : Triple r) :=
  p x i.1 * (p (x+q.1) i.2.1 * p (x+q.2) i.2.2) * p (x+q.1+q.2) (closing i)

theorem Weights.triplet_sum {p : E → Z r → ℝ} (hp : Weights m p) (q : E × E) (x : E) :
    HasSum (triplet p q x) (density p q x) := by
  have hbc := (hp.summable (x+q.1)).mul_of_nonneg (hp.summable (x+q.2))
    (hp.nonneg _) (hp.nonneg _)
  have habc := (hp.summable x).mul_of_nonneg hbc (hp.nonneg _)
    (fun _ => mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))
  have hs : Summable (triplet p q x) := by
    refine Summable.of_nonneg_of_le ?_ ?_ habc
    · exact fun _ => mul_nonneg (mul_nonneg (hp.nonneg _ _)
        (mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _))) (hp.nonneg _ _)
    · intro i
      exact mul_le_of_le_one_right
        (mul_nonneg (hp.nonneg _ _) (mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _)))
        (((hp.summable (x+q.1+q.2)).le_tsum (closing i)
        (fun _ _ => hp.nonneg _ _)).trans (hp.bound _))
  rw [← show (∑' i, triplet p q x i) = density p q x by
        rw [hs.tsum_prod,density]
        apply tsum_congr
        intro i
        rw [(hs.prod_factor i).tsum_prod]
        simp only [triplet,closing,mul_assoc]]
  exact hs.hasSum

def amplitude (F : E → Torus r → ℂ) (q : E × E) (x : E) (i : Triple r) :=
  ‖mFourierCoeff (F x) i.1‖ * (‖mFourierCoeff (F (x+q.1)) i.2.1‖ *
    ‖mFourierCoeff (F (x+q.2)) i.2.2‖) * ‖mFourierCoeff (F (x+q.1+q.2)) (closing i)‖

omit [MeasurableSpace E] in
theorem amplitude_sq (F : E → Torus r → ℂ) (q : E × E) (x : E) (i : Triple r) :
    (amplitude F q x i)^2 = triplet (power F) q x i := by
  simp only [amplitude,triplet,power,mul_pow]

omit [MeasurableSpace E] in
theorem vertex_norm (F G : E → Torus r → ℂ) (q : E × E) (x : E) (i : Triple r) :
    ‖vertex F G q x i‖ = amplitude F q x i * amplitude G q x i := by
  simp only [vertex,amplitude,jointAmp,cross,norm_mul,Complex.norm_conj]
  ac_rfl

omit [MeasurableSpace E] in
theorem vertex_le (F G : E → Torus r → ℂ) (q : E × E) (x : E) (i : Triple r) :
    (vertex F G q x i).re ≤ (triplet (power F) q x i + triplet (power G) q x i)/2 := by
  apply le_trans (Complex.re_le_norm _)
  rw [vertex_norm,← amplitude_sq,← amplitude_sq]
  nlinarith only [sq_nonneg (amplitude F q x i - amplitude G q x i)]

theorem pointwise (hF : Field m F) (hG : Field m G) (q : E × E) (x : E) :
    (∫ w, delta q.1 (delta q.2 (wave F G w)) x ∂haar r).re ≤
      (density (power F) q x + density (power G) q x)/2 :=
  hasSum_le (vertex_le F G q x) (RCLike.hasSum_re ℂ (hF.vertex_sum hG q x))
    (((hF.weights.triplet_sum q x).add (hG.weights.triplet_sum q x)).div_const 2)

#print axioms pointwise
end Cyclic.Sharp.Last
