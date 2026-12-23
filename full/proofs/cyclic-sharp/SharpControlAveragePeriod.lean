import SharpControlAverageDefs

/-! Period six in the passive directions and constancy of the lattice
automorphy multiplier along the chosen flat. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory
open scoped Classical Matrix
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

lemma six_q (G : Model d) (χ : Z (count G 3)) {x : Horiz G} (hx : integral x) :
    ∃ m : ℤ, q G χ ((6:ℝ) • x) = m := by
  have hn : integral (-x) := by simpa only [zero_sub] using integral_zero.sub hx
  obtain ⟨m,hm⟩ := H_integral G χ hx hx
  obtain ⟨n,hn'⟩ := H_integral G χ hn hn
  refine ⟨27*m-9*n,?_⟩
  rw [q_scaled,H₂,H₃,hm,hn']
  push_cast
  ring

lemma six_C (G : Model d) (l : MidFreq G) {x : Horiz G} (hx : integral x) :
    ∃ m : ℤ, pairing l (C G ((6:ℝ) • x) ((6:ℝ) • x)) / 2 = m := by
  obtain ⟨m,hm⟩ := pairing_whole l (C_integral G hx hx)
  refine ⟨18*m,?_⟩
  rw [← Clinear_apply,map_smul,map_smul (Clinear G),LinearMap.smul_apply,Clinear_apply,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,hm]
  push_cast
  ring

namespace Flat
variable (h : p.Flat i)
include h

lemma radical : Radical G χ p.span (realSpace i.K) :=
  radical_of_rat G χ p.contains h.passive h.middle

lemma obstruction_vanish : ∀ t ∈ realSpace i.K, ∀ y, obstruction G χ p.origin y t = 0 :=
  obstruction_zero G χ p.origin h.top

lemma gauge_fixed {x : Cover G} (hx : x ∈ p.kept) {z : Horiz G}
    (hz : z ∈ realSpace i.K) (n : Period G) :
    gaugePhase G χ U n (x+(z,0)) = gaugePhase G χ U n x := by
  rw [gaugePhase_bilinear G χ U h.radical hz (p.kept_coset hx),gaugeForm_apply,
    h.obstruction_vanish z hz,h.obstruction_vanish z hz,zero_div,zero_add,add_zero]

lemma signal_shift (x : Cover G) {z : Horiz G} (hz : z ∈ realSpace i.K) (n : Period G) :
    p.signal (x+(z,0)+shiftVector G χ n) =
      Gowers.e (gaugePhase G χ U n x) * p.signal (x+(z,0)) := by
  rw [p.signal_shift]
  by_cases hx : x ∈ p.kept
  · rw [h.gauge_fixed hx hz]
  have hn := mt (p.kept_passive x (h.radical.passive hz)).mp hx
  rw [signal,Set.indicator_of_notMem hn,mul_zero,mul_zero]

lemma six_period (x : Cover G) (n : Z s) :
    p.signal (x + (i.re ((6:ℝ) • realZ n),0)) = p.signal x := by
  let m : Period G := (6:ℤ) • i.iz n
  have he : realZ m = (6:ℝ) • realZ (i.iz n) := by
    ext j
    simp [m,realZ]
  have hi : i.re ((6:ℝ) • realZ n) = realZ m := by rw [map_smul,i.cast,he]
  have hz : realZ m ∈ realSpace i.K := by rw [← hi,← i.range_eq];exact ⟨_,rfl⟩
  have hm := (kernel_integer G χ m).mp (h.radical.passive hz)
  have hv : (i.re ((6:ℝ) • realZ n),(0:MidFreq G)) = shiftVector G χ m := by
    simp only [shiftVector,hm,hi]
  rw [hv,p.signal_shift]
  by_cases hx : x ∈ p.kept
  · have hop := h.obstruction_vanish _ hz (passPart G χ U x.1)
    rw [obstruction_apply,evenA_eq G χ (pass_mem G χ U _) (h.radical.passive hz)] at hop
    have hc := gaugePhase_radical G χ U h.radical hz (p.kept_coset hx)
    rw [passivePhase,hop,zero_div,sub_zero,he] at hc
    obtain ⟨a,ha⟩ := six_q G χ (integral_realZ (i.iz n))
    obtain ⟨b,hb⟩ := six_C G x.2 (integral_realZ (i.iz n))
    rw [hc,ha,hb,← Int.cast_add,Twist.phase_int,one_mul]
  rw [signal,Set.indicator_of_notMem hx,mul_zero]

end Flat

lemma flat_mem (i : Primitive (count G 1) s) (t : Vec s) : i.re t ∈ realSpace i.K := by
  rw [← i.range_eq]
  exact ⟨_,rfl⟩

#print axioms Flat.gauge_fixed
#print axioms Flat.six_period
end Cyclic.Sharp.Vertical.Packet
