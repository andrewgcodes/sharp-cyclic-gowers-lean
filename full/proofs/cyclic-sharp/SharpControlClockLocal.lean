import SharpObstructionClockDefs
import SharpCoordFree

/-! Without translating the clock, the suspension readout has a
pointwise stabilizer. A linear orbit can also be chosen as an integer
cycle with its prescribed first step, including at period one. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Control.Period
open scoped NNReal
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {F : Vec d → ℂ} {q : ℝ → Vec d} {ρ : ℝ → ℝ}

lemma readout_at_tick (x y : Vec (Control.Period.dim G)) (ht : tick G y = 0)
    (hv : atTime G (Int.fract (tick G x)) y = 0) :
    readout G F q ρ ((H G).mul y x) = readout G F q ρ x := by
  have he : ((Control.Period.read G y).op (Control.Period.read G x)).t = (Control.Period.read G x).t :=
    (show tick G y + tick G x = tick G x by rw [ht,zero_add])
  have hs : -(⌊(Control.Period.read G x).t⌋ : ℝ) + (Control.Period.read G x).t = Int.fract (tick G x) := by
    unfold tick Int.fract
    ring
  change (Control.Period.read G y).value _ = 0 at hv
  simp only [readout,read_mul,evalJet,he,Jet.op_value,hs,hv,G.zero_mul]

theorem readout_local {B : Regular.Readout (H G)}
    (h : ∀ x, B ((H G).project x) = readout G F q ρ x) : LocalTest G B := by
  intro a b ht hv
  rw [h,h,readout_at_tick a b ht hv]

lemma local_decoder {L : ℝ} (hL : 0 ≤ L) (h : (H G).Decoder 1 L (readout G F q ρ)) :
    ∃ B : Regular.Readout (H G), LocalTest G B ∧ (∀ x, ‖B x‖ ≤ 1) ∧
      LipschitzWith (Real.toNNReal L) B ∧ ∀ x, B ((H G).project x) = readout G F q ρ x := by
  obtain ⟨b,hb,hb₁,hl⟩ := h.quotient hL
  have he : Real.toNNReal L = ⟨L,hL⟩ := NNReal.eq (Real.coe_toNNReal L hL)
  rw [he]
  let B : Regular.Readout (H G) := ⟨b,hl.continuous⟩
  exact ⟨B,readout_local (B := B) hb,hb₁,hl,hb⟩

variable [NeZero p]

lemma linear_cycle_exact {a : Vec d} (ha : G.Linear p a) :
    ∃ v : Cycle G p, v.path 1 = a ∧ ∀ x : ZMod p, v.rep x = G.orbit a x := by
  let v := cycleTo G p (G.pow a p) ha
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he (n : ℤ) : v.path n = G.exp ((n:ℝ) • G.log a) := by
    change G.exp ((n:ℝ) • ((p:ℝ)⁻¹ • G.log (G.pow a p))) = _
    rw [G.log_pow,inv_smul_smul₀ hp]
  refine ⟨v,by rw [he,Int.cast_one,one_smul,G.exp_log],fun x => ?_⟩
  rw [Cycle.rep,he,Int.cast_natCast,G.exp_nat,G.exp_log,Model.orbit]

#print axioms readout_local
#print axioms local_decoder
#print axioms linear_cycle_exact
end Cyclic.Sharp.Obstruction
