import SharpControlClockLocal

/-!
# Suspension at a fixed clock

The initial clock is zero. Each suspended point is sampled without a
change of origin, leaving the stabilizer of its clock fibre unchanged.
The readout budget depends only on the original model bounds and the
slope of the cutoff.
-/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Control.Period Finset
open scoped NNReal BigOperators
set_option autoImplicit false
variable {d D M p : ℕ} {G : Model d} {L R : ℝ}

lemma clock_budget (hd : d ≤ D) (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (1+R+L)*((1+(d:ℝ)+M)^24)^13 ≤ segmentBudget D M L R := by
  rw [← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_right₀ (show (1:ℝ) ≤ 1+(d:ℝ)+M from
    (by norm_num : (1:ℝ) ≤ 2).trans (base_two d hM)) (show 24*13 ≤ 1248 by decide)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_left (add_le_add_right (Nat.cast_le.mpr hd) _) _) _

variable [NeZero p]

/-- Exact realization of the cutoff sequence, with an exact first step. -/
theorem clock_lift_exact (hd : d ≤ D) (hM : 1 ≤ M) (hG : G.PresentationHeight M)
    (hL : 0 ≤ L) {ρ : ℝ → ℝ} (hρ : Cut R ρ)
    {g : ℤ → Vec d} (hg : G.Curve g) {F : Vec d → ℂ} (hF : G.Decoder 1 L F) :
    ∃ v : Cycle (H G) p, tick G (v.path 1) = 1/(p:ℝ) ∧
      ∃ B : Regular.Readout (H G), LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧
        LipschitzWith (Real.toNNReal (segmentBudget D M L R)) B ∧
        ∀ x : ZMod p, B ((H G).project (v.rep x)) = (ρ (x.val/p) : ℂ) * F (g x.val) := by
  obtain ⟨u,hu,he⟩ := regular_stretch hg p 0
  obtain ⟨q,γ,hq,hsmall,hγ,hi,hprod⟩ := hu.reduce
  obtain ⟨h,hflow⟩ := flow_exists hγ
  obtain ⟨v,hv,horbit⟩ := linear_cycle_exact (hflow.linear (N := p) hi)
  have hdr := readout_decoder (Control.control_explicit d G M hM hG) (ctrl_size d hM)
    hF hL (controlled hq hsmall) hρ
  obtain ⟨B,hlocal,hb,hl,hread⟩ := local_decoder (segmentBudget_nonneg D M hL hρ.pos)
    (decoder_weaken hdr (clock_budget hd hM hL hρ.pos))
  refine ⟨v,by rw [hv];exact hflow.time _,B,hlocal,hb,hl,fun x => ?_⟩
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs : (x.val:ℝ)/p ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hpos).mpr (Nat.cast_lt.mpr x.val_lt)⟩
  rw [hread,horbit,hflow.orbit,readout_flow hflow hi hF _ _ hs,hprod,he _ x.val]
  rw [mul_div_cancel₀ _ hpos.ne',Nat.cast_zero,add_zero,Int.cast_natCast]

/-- Uniform L¹ approximation retaining both the ticking constraint and
the evaluation stabilizer on every clock fibre. -/
theorem clock_lift (hd : d ≤ D) (hM : 1 ≤ M) (hG : G.PresentationHeight M)
    (hL : 0 ≤ L) (hR : 0 < R) (hp : R ≤ p)
    {g : ℤ → Vec d} (hg : G.Curve g) {F : Vec d → ℂ} (hF : G.Decoder 1 L F) :
    ∃ v : Cycle (H G) p, Ticking G v ∧ ∃ B : Regular.Readout (H G), LocalTest G B ∧
      (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith (Real.toNNReal (segmentBudget D M L R)) B ∧
      (𝔼 x : ZMod p, ‖F (g x.val) - B ((H G).project (v.rep x))‖) ≤ 4/R := by
  obtain ⟨v,hv,B,hlocal,hb,hl,he⟩ := clock_lift_exact (p := p) hd hM hG hL
    (plateau_cut hR.le) hg hF
  refine ⟨v,⟨0,by rw [hv,Int.cast_zero,add_zero]⟩,B,hlocal,hb,hl,le_trans ?_ (plateau_mean hR hp)⟩
  apply expect_le_expect
  intro x _
  rw [he,← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)

/-- Quotient version, allowing arbitrary finite presentation height. -/
theorem clock_lift_space (hd : d ≤ D) (hG : G.PresentationHeight M)
    (hR : 0 < R) (hp : R ≤ p) {g : ℤ → Vec d} (hg : G.Curve g)
    {F : G.Space → ℂ} {A : ℝ≥0} (hF : ∀ x, ‖F x‖ ≤ 1) (hl : LipschitzWith A F) :
    ∃ v : Cycle (H G) p, Ticking G v ∧ ∃ B : Regular.Readout (H G), LocalTest G B ∧
      (∀ x, ‖B x‖ ≤ 1) ∧
      LipschitzWith (Real.toNNReal (segmentBudget D (max 1 M) A R)) B ∧
      (𝔼 x : ZMod p, ‖F (G.project (g x.val)) - B ((H G).project (v.rep x))‖) ≤ 4/R := by
  have hh : G.PresentationHeight (max 1 M) := fun i j k =>
    (hG i j k).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hdec : G.Decoder 1 A (fun x => F (G.project x)) := by
    refine ⟨fun _ => hF _,fun x y => ?_⟩
    rw [← dist_eq_norm_sub]
    exact hl.dist_le_mul _ _
  exact clock_lift hd (le_max_left _ _) hh A.coe_nonneg hR hp hg hdec

#print axioms clock_lift_exact
#print axioms clock_lift
#print axioms clock_lift_space
end Cyclic.Sharp.Obstruction
