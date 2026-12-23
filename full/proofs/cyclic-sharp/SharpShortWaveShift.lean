import SharpShortWaveDefs

/-! Flat signal products are independent of the chosen real lift.
An integer shift *within* the flat multiplies each section by a
constant times a character of the label. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

def turn (G : Model d) (χ : Z (count G 3)) (n : Period G) (x : Cover G) :=
  Gowers.e (q G χ (realZ n) + pairing x.2 (C G (realZ n) (realZ n)) / 2)

lemma turn_norm (G : Model d) (χ : Z (count G 3)) (n : Period G) (x : Cover G) :
    ‖turn G χ n x‖ = 1 := Twist.phase_norm _

lemma turn_add (G : Model d) (χ : Z (count G 3)) (n : Period G) (x y : Cover G) :
    turn G χ n (x+y) = turn G χ n x *
      Gowers.e (pairing y.2 (C G (realZ n) (realZ n)) / 2) := by
  rw [turn,turn,Prod.snd_add,pairing_add,add_div,← add_assoc,Twist.phase_add]

namespace Flat
variable (h : p.Flat i)
include h

lemma flat_period (x : Cover G) (n : Z s) :
    p.signal (x + (i.re (realZ n),0)) = turn G χ (i.iz n) x * p.signal x := by
  have hz : realZ (i.iz n) ∈ realSpace i.K := by rw [← i.cast]; exact flat_mem _ _
  have hm := (kernel_integer G χ (i.iz n)).mp (h.radical.passive hz)
  have hv : (i.re (realZ n),(0:MidFreq G)) = shiftVector G χ (i.iz n) := by
    rw [shiftVector,hm,i.cast]
  rw [hv,p.signal_shift]
  by_cases hx : x ∈ p.kept
  · have hop := h.obstruction_vanish _ hz (passPart G χ U x.1)
    rw [obstruction_apply,evenA_eq G χ (pass_mem G χ U _) (h.radical.passive hz)] at hop
    have hc := gaugePhase_radical G χ U h.radical hz (p.kept_coset hx)
    rw [passivePhase,hop,zero_div,sub_zero] at hc
    rw [hc,turn]
  · rw [signal,Set.indicator_of_notMem hx,mul_zero,mul_zero]

lemma section_phase {x y : Cover G} (he : Ext.lift (M G χ) x = Ext.lift (M G χ) y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : Vec s,
      p.signal (x + (i.re z,0)) = c * p.signal (y + (i.re z,0)) := by
  obtain ⟨n,hn⟩ := Lifted.same_lift he
  refine ⟨Gowers.e (gaugePhase G χ U n y),Twist.phase_norm _,?_⟩
  intro z
  rw [hn,add_right_comm]
  exact h.signal_shift y (flat_mem i z) n

lemma section_pair {x y : Cover G} (he : Ext.lift (M G χ) x = Ext.lift (M G χ) y)
    (b c : Vec s) :
    p.signal (x + (i.re b,0)) * conj (p.signal (x + (i.re c,0))) =
      p.signal (y + (i.re b,0)) * conj (p.signal (y + (i.re c,0))) := by
  obtain ⟨z,hz,H⟩ := h.section_phase he
  rw [H,H,map_mul,mul_mul_mul_comm,Lifted.unit_right hz,one_mul]

lemma corrected_lift (t : Torus s) (x : Cover G) :
    Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0 t (Ext.lift (M G χ) x) =
      p.signal x * conj (p.signal (x + Sharp.Flat.v i t)) := by
  have hh := h.section_pair (Ext.lift_sectionRep (Ext.lift (M G χ) x)) 0 (Ext.rep t)
  simp only [map_zero,show ((0:Horiz G),(0:MidFreq G)) = (0:Cover G) from rfl,add_zero] at hh
  simp only [Lifted.correctedK,Lifted.modulated,Pi.zero_apply,Twist.phase_zero,one_mul,Gowers.delta]
  exact hh

lemma offset_phase (j : Primitive s r) (t : Torus s) (x : Extension G χ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, p.offset i j t x v =
      c * p.track (i.comp j) (x+Ext.lift (M G χ) (Sharp.Flat.v i t)) v := by
  have he : Ext.lift (M G χ) (Ext.sectionRep x + Sharp.Flat.v i t) =
      Ext.lift (M G χ) (Ext.sectionRep (x+Ext.lift (M G χ) (Sharp.Flat.v i t))) := by
    rw [map_add,Ext.lift_sectionRep,Ext.lift_sectionRep]
  obtain ⟨c,hc,H⟩ := h.section_phase he
  exact ⟨c,hc,fun v => H (j.re ((6:ℝ) • Ext.rep v))⟩

lemma offset_coeff_norm (j : Primitive s r) (t : Torus s) (x : Extension G χ) (k : Z r) :
    ‖mFourierCoeff (p.offset i j t x) k‖ =
      ‖mFourierCoeff (p.track (i.comp j) (x+Ext.lift (M G χ) (Sharp.Flat.v i t))) k‖ := by
  obtain ⟨c,hc,H⟩ := h.offset_phase j t x
  have he : mFourierCoeff (p.offset i j t x) k =
      c * mFourierCoeff (p.track (i.comp j) (x+Ext.lift (M G χ) (Sharp.Flat.v i t))) k := by
    rw [coeff_integral,coeff_integral,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [H,mul_left_comm]
  rw [he,norm_mul,hc,one_mul]

end Flat
#print axioms Flat.flat_period
#print axioms Flat.corrected_lift
#print axioms Flat.offset_coeff_norm
end Cyclic.Sharp.Vertical.Packet
end
