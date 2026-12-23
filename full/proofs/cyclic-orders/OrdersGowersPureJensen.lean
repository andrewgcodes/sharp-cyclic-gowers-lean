import OrdersPartnersCrossDefs
import OrdersCoordTorus

/-! Jensen's inequality on each partial coefficient. Finite subsums
suffice, so there is no need to truncate the spectrum uniformly. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pure
open Sharp MeasureTheory Filter UnitAddTorus
open scoped Classical ComplexConjugate BigOperators Matrix
set_option autoImplicit false
variable {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
  {θ : Z d → ℂ} {f : Vec d → ℂ}

open Toral Finset

def slice (i : Torus s →+ Torus d) (g : Torus d → ℂ) (x : Torus d) (t : Torus s) :=
  g (x+i t)

def fourth (g : Torus s → ℂ) := ∑' l, ‖mFourierCoeff g l‖^4

lemma fourth_nonneg (g : Torus s → ℂ) : 0 ≤ fourth g :=
  tsum_nonneg fun _ => pow_nonneg (norm_nonneg _) _

lemma fourth_le {g : Torus s → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    fourth g ≤ 1 := by
  have hp := torus_parseval (MemLp.of_bound hg.aestronglyMeasurable 1
    (μ := haar s) (p := 2) (Eventually.of_forall hb))
  have hle := hp.tsum_eq.le.trans (unit_square_le hb)
  apply le_trans _ hle
  refine (Twist.fourth_moment hg hb).summable.tsum_le_tsum ?_ hp.summable
  intro l
  have hs := (hp.summable.le_tsum l (fun _ _ => sq_nonneg _)).trans hle
  rw [show (4:ℕ)=2*2 from rfl,pow_mul]
  exact pow_le_of_le_one (sq_nonneg _) hs (by decide)

lemma sq_mean {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (h : Integrable g μ) (hs : Integrable (fun x => (g x)^2) μ) :
    (∫ x, g x ∂μ)^2 ≤ ∫ x, g x ^ 2 ∂μ := by
  let a := ∫ x, g x ∂μ
  have he : (∫ x, (2*a*g x) ∂μ) ≤ ∫ x, ((g x)^2+a^2) ∂μ :=
    integral_mono (h.const_mul _) (hs.add (integrable_const _)) fun x => by
      nlinarith only [sq_nonneg (g x - a)]
  rw [integral_const_mul,integral_add hs (integrable_const _),integral_const,probReal_univ,
    one_smul] at he
  change a^2 ≤ _
  change 2*a*a ≤ _ at he
  linarith

variable {i : Torus s →+ Torus d} {g : Torus d → ℂ} {G : Torus d → Torus d → ℂ}

lemma measurable_slice (hi : Measurable i) (hg : Measurable g) (x : Torus d) :
    Measurable (slice i g x) := hg.comp (measurable_const.add hi)

lemma fourth_measurable (hi : Measurable i) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : Torus d × Torus d => fourth (slice i (G p.1) p.2)) :=
  Measurable.tsum (fun l => (measurable_partialCoeff i hi hG l).norm.pow_const (4:ℕ))

lemma fourth_integrable (hi : Measurable i) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x => fourth (slice i g x)) (haar d) := by
  have hm : Measurable (fun x => fourth (slice i g x)) :=
    Measurable.tsum (fun l => (partialCoeff_measurable i hi hg l).norm.pow_const (4:ℕ))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (fourth_nonneg _)]
  exact fourth_le (measurable_slice hi hg x) (fun _ => hb _)

lemma partial_pow_integrable (hi : Measurable i) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (l : Z s) (n : ℕ) :
    Integrable (fun x => ‖partialCoeff i g l x‖^n) (haar d) := by
  apply Integrable.of_bound ((partialCoeff_measurable i hi hg l).norm.pow_const n).aestronglyMeasurable 1
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_one₀ (norm_nonneg _) (partialCoeff_bound i hb _ _)

theorem jensen (hi : Measurable i) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    (∑' l, power (haar d) i g l ^ 2) ≤ ∫ x, fourth (slice i g x) ∂haar d := by
  apply (power_square_hasSum (haar d) i hi hg hb).summable.tsum_le_of_sum_le
  intro S
  have hl (l : Z s) : power (haar d) i g l ^ 2 ≤ ∫ x, ‖partialCoeff i g l x‖^4 ∂haar d := by
    have h₄ := partial_pow_integrable hi hg hb l 4
    simp only [show (4:ℕ) = 2*2 from rfl,pow_mul] at h₄ ⊢
    exact sq_mean (partial_pow_integrable hi hg hb l 2) h₄
  refine (sum_le_sum (fun l _ => hl l)).trans ?_
  have hS := fun l (_ : l ∈ S) => partial_pow_integrable hi hg hb l 4
  rw [← integral_finsetSum _ hS]
  refine integral_mono (integrable_finsetSum S hS) (fourth_integrable hi hg hb) fun x => ?_
  exact (Twist.fourth_moment (measurable_slice hi hg x) (C := 1) (fun _ => hb _)).summable.sum_le_tsum
    S (fun _ _ => pow_nonneg (norm_nonneg _) _)

#print axioms jensen

end Cyclic.Orders.Nil.Pure
end
