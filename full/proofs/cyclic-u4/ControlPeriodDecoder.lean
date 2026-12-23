import ControlPeriodStep
import ControlPeriodOrbit

/-! A right-lattice invariant readout. With translation first the moving
curve is evaluated at minus the integer part of the clock. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {F : Vec d → ℂ} {D L B : ℝ}
  {q : ℝ → Vec d} {ρ : ℝ → ℝ}

def evalJet (G : Model d) (F : Vec d → ℂ) (q : ℝ → Vec d) (ρ : ℝ → ℝ) (p : Jet G) :=
  let u := Int.fract p.t
  (ρ u : ℂ) * F (G.mul (q u) (p.value (-↑⌊p.t⌋)))

def readout (G : Model d) (F : Vec d → ℂ) (q : ℝ → Vec d) (ρ : ℝ → ℝ)
    (x : Vec (dim G)) := evalJet G F q ρ (read G x)

lemma eval_bound (hF : G.Decoder 1 L F) (q : ℝ → Vec d) (ρ : ℝ → ℝ) (p : Jet G) :
    ‖evalJet G F q ρ p‖ ≤ ‖ρ (Int.fract p.t)‖ := by
  simp only [evalJet,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (hF.1 _)

lemma readout_invariant (hF : G.Decoder 1 L F) (q : ℝ → Vec d) (ρ : ℝ → ℝ) :
    (H G).Invariant (readout G F q ρ) := by
  intro x y hy
  have hi := (integer_read G y).mp hy
  simp only [readout,read_mul,evalJet,Jet.op_value]
  generalize read G x = p
  generalize read G y = r at hi ⊢
  obtain ⟨n,hn⟩ := hi.t
  have he : (p.op r).t = p.t + n := congrArg (p.t + ·) hn
  have hs : -((⌊p.t⌋ : ℝ) + n) + n = -(⌊p.t⌋:ℝ) := by ring
  rw [he,Int.fract_add_intCast,Int.floor_add_intCast,Int.cast_add,hn,hs,
    ← G.assoc,hF.invariant]
  exact hi.value ⟨-(⌊p.t⌋+n),by simp⟩

lemma eval_local (hc : G.Control D) (hD : 19 ≤ D) (hF : G.Decoder 1 L F) (hL : 0 ≤ L)
    (hq : Controlled q) (hρ : Cut B ρ)
    (b : Vec (dim G)) (p : Jet G) (hb : ‖b‖ ≤ 1) :
    ‖evalJet G F q ρ ((read G b).op p) - evalJet G F q ρ p‖ ≤
      (B + L * D^13) * ‖b‖ := by
  let r := read G b
  have ht : (r.op p).t - p.t = r.t := add_sub_cancel_right _ _
  have hh : ‖(r.op p).t - p.t‖ ≤ ‖b‖ := ht ▸ time_norm G b
  by_cases he : ⌊p.t⌋ = ⌊(r.op p).t⌋
  · let u := Int.fract p.t
    let v := Int.fract (r.op p).t
    have hu : u ∈ UnitI := fract_unit _
    have hv : v ∈ UnitI := fract_unit _
    have hd : ‖v-u‖ ≤ ‖b‖ := by
      dsimp only [v,u,Int.fract]
      rw [← he,sub_sub_sub_cancel_right]
      exact hh
    have hl := (hρ.lip hv hu).trans (mul_le_mul_of_nonneg_left hd hρ.pos)
    have hm := move hc hD hF hL (q v) (r.value u) (q u) (p.value (-↑⌊p.t⌋))
      (hq.size hv) (hq.size hu) hb (value_norm G b hu)
      ((hq.lip hv hu).trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    have hsum : -(⌊p.t⌋ : ℝ) + p.t = u := by unfold u Int.fract; ring
    change ‖evalJet G F q ρ (r.op p) - evalJet G F q ρ p‖ ≤ _
    simp only [evalJet,Jet.op_value,← he,hsum]
    rw [add_mul]
    exact (weighted_diff (hF.1 _) (hρ.size hu)).trans (add_le_add hl hm)
  have hw := (hρ.seam he).trans (mul_le_mul_of_nonneg_left hh hρ.pos)
  have hd := hc.one
  have h' : 0 ≤ L * D ^ 13 * ‖b‖ := by positivity
  apply (norm_sub_le_of_le (eval_bound hF q ρ (r.op p)) (eval_bound hF q ρ p)).trans
  rw [add_comm,add_mul]
  exact hw.trans (le_add_of_nonneg_right h')

lemma decoder_weaken {L' : ℝ} (hF : G.Decoder 1 L F) (h : L ≤ L') : G.Decoder 1 L' F :=
  ⟨hF.1,fun x y => (hF.2 x y).trans (mul_le_mul_of_nonneg_right h (G.dist_nonneg _ _))⟩

theorem readout_decoder (hc : G.Control D) (hD : 19 ≤ D) (hF : G.Decoder 1 L F)
    (hL : 0 ≤ L) (hq : Controlled q) (hρ : Cut B ρ) :
    (H G).Decoder 1 ((1+B+L)*D^13) (readout G F q ρ) := by
  have hB := hρ.pos
  have h1 : 1 ≤ D^13 := one_le_pow₀ hc.one
  have h2 : 2 ≤ D^13 := (show (2:ℝ) ≤ D by linarith).trans (le_self_pow₀ hc.one (by decide))
  refine (H G).decoder_of_small_steps (r := 1) (by positivity) ?_
    (fun x => (eval_bound hF q ρ _).trans (hρ.size (fract_unit _)))
    (readout_invariant hF _ _) ?_
  · rw [mul_one]
    exact (show (1:ℝ)+1 ≤ 2 by norm_num).trans
      (h2.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  intro b x hb
  rw [readout,read_mul]
  have he : B+L*D^13 ≤ (1+B+L)*D^13 := by nlinarith
  exact (eval_local hc hD hF hL hq hρ b (read G x) hb.le).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

lemma readout_flow {γ : ℝ → Vec d} {h : ℝ → Vec (dim G)}
    (hf : Flow G γ h) (hi : GridIntegral γ) (hF : G.Decoder 1 L F)
    (q : ℝ → Vec d) (ρ : ℝ → ℝ) {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    readout G F q ρ (h s) = (ρ s : ℂ) * F (G.mul (q s) (γ s)) := by
  simp only [readout,evalJet,hf.time,Int.fract_eq_self.mpr hs,Int.floor_eq_zero_iff.mpr hs,
    Int.cast_zero,neg_zero,hf.eval,difference,zero_add,← G.assoc]
  rw [hF.invariant]
  exact G.inv_integral (by simpa using hi 0 (by decide))

#print axioms readout_invariant
#print axioms readout_decoder
#print axioms readout_flow
end Cyclic.Control.Period
