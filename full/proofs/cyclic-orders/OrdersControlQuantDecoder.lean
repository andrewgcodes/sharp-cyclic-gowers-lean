import OrdersControlQuantShift

/-! The cost of the clock seam, the change of basis and translation
is absorbed in a fixed power of the common bound. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period.Quant
open Control.Period (Cut fract_unit)
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {C U B L : ℝ} {ρ : ℝ → ℝ} {F : Vec d → ℂ}

def decoderExp (k : ℕ) := 1 + (2+degree k)
def totalExp (k : ℕ) := decoderExp k + degree k

lemma pow_two {n : ℕ} (hu : 2 ≤ U) (hn : 1 ≤ n) : 2 ≤ U^n :=
  hu.trans (le_self_pow₀ (by linarith) (by omega))

lemma weaken {L' : ℝ} (h : G.Decoder 1 L F) (hle : L ≤ L') : G.Decoder 1 L' F :=
  ⟨h.1,fun x y => (h.2 x y).trans (mul_le_mul_of_nonneg_right hle (G.dist_nonneg _ _))⟩

lemma readout_axis (hk : 1 ≤ G.step) (h : CurveBound G.step C) (hc : C ≤ U)
    (hu : 2 ≤ U) (hg : G.ChartBound U) (hF : G.Decoder 1 L F) (hl : 0 ≤ L) (hL : L ≤ U)
    (hρ : Cut B ρ) (hB : B ≤ U) {a : Coeff G} (ha : a ∈ Set.Icc 0 1)
    (i : Fin (dim G)) (t : ℝ) (x : Jet G) :
    ‖readout G F a ρ ((H G).mul (axis i t) x) - readout G F a ρ x‖ ≤
      U^(2+degree G.step)*|t| := by
  have hU := hg.one
  have h₀ := zero_le_one.trans hU
  by_cases ht : |t| ≤ 1
  · have htick : ‖tick G (axis i t)‖ ≤ U^degree G.step*‖axis i t‖ := by
      rw [norm_axis]
      exact (tick_axis G i t).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hU))
    have hs := axis_shift hk h hc hg a ha (fract_unit (tick G x)) i ht
    have hs' : ‖shift G a (Int.fract (tick G x)) (axis i t)‖ ≤ U^degree G.step * ‖axis i t‖ :=
      by rwa [norm_axis]
    have bound := readout_step hF hl hρ (one_le_pow₀ hU) _ x htick hs'
    rw [norm_axis,← add_mul] at bound
    rw [pow_add]
    have he : B + L ≤ U^2 := by nlinarith
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (pow_nonneg h₀ _)) (abs_nonneg _))
  have hr (y) := (readout_le hF a ρ y).trans (hρ.size (fract_unit _))
  exact (norm_sub_le_of_le (hr _) (hr _)).trans
    ((show (1:ℝ)+1 = 2 by norm_num).le.trans
      ((pow_two hu (show 1 ≤ 2+degree G.step by omega)).trans
        (le_mul_of_one_le_right (by positivity) (le_of_not_ge ht))))

theorem decoder (hk : 1 ≤ G.step) (h : CurveBound G.step C) (hc : C ≤ U)
    (hu : 2 ≤ U) (hg : G.ChartBound U) (hd : (dim G:ℝ) ≤ U)
    (hF : G.Decoder 1 L F) (hl : 0 ≤ L) (hL : L ≤ U)
    (hρ : Cut B ρ) (hB : B ≤ U) {a : Coeff G} (ha : a ∈ Set.Icc 0 1) :
    (H G).Decoder 1 (U^decoderExp G.step) (readout G F a ρ) := by
  have h₀ := zero_le_one.trans hg.one
  have hs := (H G).decoder_of_generators (by positivity : 0 ≤ U^(2+degree G.step))
    (fun x => (readout_le hF a ρ x).trans (hρ.size (fract_unit _))) (readout_invariant hF a ρ)
    (readout_axis hk h hc hu hg hF hl hL hρ hB ha)
  refine weaken hs ?_
  rw [decoderExp,pow_add U 1,pow_one]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem left_decoder (hu : 2 ≤ U) (hg : G.ChartBound U)
    (hF : G.Decoder 1 (U^decoderExp G.step) F) {a : Vec d} (ha : ‖a‖ ≤ 1) :
    G.Decoder 1 (U^totalExp G.step) (fun x => F (G.mul a x)) := by
  have h₀ := zero_le_one.trans hg.one
  refine G.decoder_of_small_steps (r := 1) (by positivity) ?_ (fun x => hF.1 _) ?_ ?_
  · rw [mul_one,one_add_one_eq_two]
    exact pow_two hu (by unfold totalExp decoderExp;omega)
  · intro x b hb
    exact (congrArg F (G.assoc a x b).symm).trans (hF.invariant _ _ hb)
  intro b x hb
  have h := (hF.step (by positivity) (conjBy G a b) (G.mul a x)).trans
    (mul_le_mul_of_nonneg_left (conjugate_bound hg ha hb.le) (by positivity))
  rw [conjBy,G.assoc,G.inv_mul_cancel,G.assoc,← mul_assoc,← pow_add] at h
  exact h

#print axioms decoder
#print axioms left_decoder
end Cyclic.Orders.Nil.Period.Quant
