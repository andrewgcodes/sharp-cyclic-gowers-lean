import SharpGowersSectionCorrection

/-!
Each true three-face correlation on Ext is an autocorrelation in
absolute value. The formulas apply for every choice of real lifts.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}

open Gowers (delta)

def sectionMean (M : Mat d m) (Q : Cover d m → ℂ) (z a b : Cover d m) :=
  ∫ x : Ext M, delta z (delta a (delta b Q)) (Ext.sectionRep x) ∂Ext.μ M

def sectionMasked (M : Mat d m) (Q : Cover d m → ℂ) (B : Set (Ext M)) (z a b : Cover d m) :=
  ∫ x in {x : Ext M | x ∈ B ∧ x + Ext.lift M z ∈ B},
    delta z (delta a (delta b Q)) (Ext.sectionRep x) ∂Ext.μ M

@[fun_prop] theorem measurable_e : Measurable Gowers.e := by unfold Gowers.e; fun_prop

theorem measurable_lin (P : Z d → Cover d m → ℝ) (a b : Cover d m) :
    Measurable (lin P a b) := by
  unfold lin; fun_prop

namespace Data
variable (h : Data M P Q)
include h

theorem wave_measurable (a b : Cover d m) : Measurable (wave M P Q a b) := by
  have hf := h.meas
  have hl := measurable_lin P a b
  unfold wave corrected Gowers.delta
  fun_prop

theorem wave_norm (a b : Cover d m) (x : Ext M) :
    ‖wave M P Q a b x‖ ≤ ‖value M Q x‖ := by
  simp only [wave, corrected, delta, norm_mul, Twist.phase_norm,one_mul,Complex.norm_conj]
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ (h.one _) (norm_nonneg _) (h.one _)))
  exact mul_le_of_le_one_right (norm_nonneg _) (h.one _)

theorem wave_square (a b : Cover d m) :
    Integrable (fun x => ‖wave M P Q a b x‖^2) (Ext.μ M) := by
  apply h.integrable.mono' ((h.wave_measurable a b).norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.wave_norm _ _ x) _

theorem wave_memLp (a b : Cover d m) : MemLp (wave M P Q a b) 2 (Ext.μ M) :=
  (memLp_two_iff_integrable_sq_norm (h.wave_measurable a b).aestronglyMeasurable).mpr
    (h.wave_square _ _)

theorem ac_section (a b z : Cover d m) :
    Overlap.ac (Ext.μ M) (wave M P Q a b) (Ext.lift M z) =
      Gowers.e (lin P a b z) * sectionMean M Q z a b := by
  unfold Overlap.ac sectionMean
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => h.wave_delta _ _ _ x)

theorem S_eq_ac (z : Ext M) (q : Ext M × Ext M) :
    ‖Signal.S (Ext.μ M) (J Q) z q‖ =
    ‖Overlap.ac (Ext.μ M) (wave M P Q (Ext.sectionRep q.1) (Ext.sectionRep q.2)) z‖ := by
  have he := h.ac_section (Ext.sectionRep q.1) (Ext.sectionRep q.2) (Ext.sectionRep z)
  rw [Ext.lift_sectionRep] at he
  rw [he,norm_mul,Twist.phase_norm,one_mul]
  rfl

theorem congr_lifts (z a b : Cover d m) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      sectionMean M Q z a b = c * Signal.S (Ext.μ M) (J Q)
        (Ext.lift M z) (Ext.lift M a,Ext.lift M b) ∧
      ∀ B : Set (Ext M), sectionMasked M Q B z a b =
        c * Signal.SB (Ext.μ M) (J Q) B (Ext.lift M z) (Ext.lift M a,Ext.lift M b) := by
  obtain ⟨c,hc,he⟩ := h.directions_congr (Ext.lift_sectionRep (Ext.lift M z)).symm
    (Ext.lift_sectionRep (Ext.lift M a)).symm (Ext.lift_sectionRep (Ext.lift M b)).symm
  refine ⟨c,hc,?_,fun B => ?_⟩
  · rw [sectionMean,Signal.S,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => he _)
  · rw [sectionMasked,Signal.SB,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => he _)

theorem S_lifts (z a b : Cover d m) :
    ‖sectionMean M Q z a b‖ = ‖Signal.S (Ext.μ M) (J Q)
      (Ext.lift M z) (Ext.lift M a,Ext.lift M b)‖ := by
  obtain ⟨_,hc,he,_⟩ := h.congr_lifts z a b
  rw [he,norm_mul,hc,one_mul]

theorem SB_lifts (B : Set (Ext M)) (z a b : Cover d m) :
    ‖sectionMasked M Q B z a b‖ = ‖Signal.SB (Ext.μ M) (J Q) B
      (Ext.lift M z) (Ext.lift M a,Ext.lift M b)‖ := by
  obtain ⟨_,hc,_,he⟩ := h.congr_lifts z a b
  rw [he,norm_mul,hc,one_mul]

theorem integral_side_max {T : Type} [AddCommGroup T] [MeasurableSpace T] [MeasurableAdd₂ T]
    (ν : Measure T) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (σ : T →+ Ext M) (hσ : Measurable σ) (y : Ext M) (q : Ext M × Ext M) :
    (∫ t, ‖Signal.S (Ext.μ M) (J Q) (y+σ t) q‖^2 ∂ν) ≤
      ∫ t, ‖Signal.S (Ext.μ M) (J Q) (σ t) q‖^2 ∂ν := by
  simp only [h.S_eq_ac]
  exact Overlap.coset_max hσ (h.wave_memLp _ _) y

end Data
#print axioms Data.S_eq_ac
#print axioms Data.congr_lifts
#print axioms Data.integral_side_max
end Cyclic.Sharp.Lifted
