import OrdersLowerClock
import SharpControlSegmentLift

/-! Lift an entire interval to the suspension with clock step 1/p.
The test has the fibre stabilizers used in the joining argument. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance
open Sharp.Obstruction (plateau_cut plateau_mean)
open Period (H tick readout)
open scoped BigOperators NNReal ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {F : Vec d → ℂ} {a : Period.Coeff G} {ρ : ℝ → ℝ}

lemma readout_local {B : (H G).Readout}
    (h : ∀ x, B ((H G).project x) = readout G F a ρ x) : LocalTest G B := by
  intro x y ht hv
  change Period.atTime G y (Int.fract (tick G x)) = 0 at hv
  have hs : -(⌊tick G x⌋:ℝ)+tick G x = Int.fract (tick G x) := by unfold Int.fract; ring
  simp only [h,readout,Period.tick_mul,ht,zero_add,Period.atTime_mul,hs,hv,G.zero_mul]

lemma linear_cycle_exact [NeZero p] {v : Vec d} (ha : G.Linear p v) :
    ∃ w : Cycle G p, w.path 1 = v ∧ ∀ x : ZMod p, w.rep x = G.orbit v x := by
  let w := cycleTo G p (G.pow v p) ha
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he (n : ℤ) : w.path n = G.exp ((n:ℝ) • G.log v) := by
    change G.exp ((n:ℝ) • ((p:ℝ)⁻¹ • G.log (G.pow v p))) = _
    rw [G.log_pow,inv_smul_smul₀ hp]
  refine ⟨w,by rw [he,Int.cast_one,one_smul,G.exp_log],fun x => ?_⟩
  rw [Cycle.rep,he,Int.cast_natCast,G.exp_nat,G.exp_log,Model.orbit]

theorem clock_lift (G : Model d) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) :
    ∃ K : ℝ≥0, ∀ (p : ℕ) [NeZero p], R ≤ (p:ℝ) → ∀ {g : ℤ → Vec d}, G.Curve g →
      ∀ {F : Vec d → ℂ}, G.Decoder 1 L F →
      ∃ v : Cycle (H G) p, Ticking G v ∧ ∃ B : (H G).Readout, LocalTest G B ∧
        (∀ x, ‖B x‖ ≤ 1) ∧ LipschitzWith K B ∧
        (𝔼 x : ZMod p, ‖F (g x.val) - B ((H G).project (v.rep x))‖) ≤ 4/R := by
  obtain ⟨K,hK,hread⟩ := Period.readout_bound G R L hL
  refine ⟨⟨K,zero_le_one.trans hK⟩,?_⟩
  intro p _ hp g hg F hF
  obtain ⟨u,hu,he⟩ := Period.stretch hg p 0
  obtain ⟨b,γ,hb,hγ,hi,hprod⟩ := hu.reduce
  obtain ⟨v,hv,ho⟩ := linear_cycle_exact (Period.flow_linear (N := p) hγ hi)
  obtain ⟨B,hB,hb₁,hl⟩ := (hread hF hb (plateau_cut hR.le)).quotient (zero_le_one.trans hK)
  let T : (H G).Readout := ⟨B,hl.continuous⟩
  refine ⟨v,⟨0,by rw [hv,Period.tick_flow,Int.cast_zero,add_zero]⟩,T,
    readout_local (B := T) hB,hb₁,hl,le_trans ?_ (plateau_mean hR hp)⟩
  apply Finset.expect_le_expect
  intro x _
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs : (x.val:ℝ)/p ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hpos).mpr (Nat.cast_lt.mpr x.val_lt)⟩
  change ‖F (g x.val) - B ((H G).project (v.rep x))‖ ≤ _
  rw [hB,ho,Period.flow_orbit hγ,Period.readout_flow hγ hi hF _ _ hs,hprod,
    he _ x.val (by rw [mul_div_cancel₀ _ hpos.ne',Nat.cast_zero,add_zero,Int.cast_natCast]),
    ← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)

lemma word_decoder {L : ℝ≥0} {F : G.Space → ℂ} (hb : ∀ x, ‖F x‖ ≤ 1)
    (hw : G.WordLipschitz L F) :
    G.Decoder 1 ((L:ℝ)*d) (fun x => F (G.project x)) := by
  have he (x y : G.Space) : dist (F x) (F y) ≤ (L:ℝ)*G.qword x y := by
    let _ := G.wordMetric
    exact LipschitzWith.dist_le_mul hw x y
  refine ⟨fun x => hb _,fun x y => ?_⟩
  rw [← dist_eq_norm_sub,mul_assoc]
  exact (he _ _).trans (mul_le_mul_of_nonneg_left (G.compare_word x y).2 L.coe_nonneg)

#print axioms clock_lift
#print axioms word_decoder
end Cyclic.Orders.Nil.Lower
end
