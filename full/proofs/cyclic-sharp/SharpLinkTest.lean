import SharpLinkBand
import SharpGowersLast
import SharpDenomLast
import SharpControlSparse

/-! The remaining horizontal frequencies give one final rational cut.
The proof estimates the dimension quadratically and the exponent of
the retained correlation linearly in the same threshold parameter. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord
open scoped Classical
set_option autoImplicit false

variable {d N n s : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

def finalCost : ℕ := 4567104 + 142722*4567104

theorem Flat.finish (h : p.Flat i) (hf : ∀ x, ‖f x‖ ≤ 1) (hn : 2 ≤ n)
    (he : eps n ≤ p.moment i) :
    ∃ Ψ : Regular.Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
      (Regular.observe G Ψ).Cover (8*(N+1)^2 + 3*(Nil.codim i.K + finalCost*n)) ∧
      eps (finalCost*n+5) ≤ ‖Regular.pointPair G f Ψ‖ := by
  obtain ⟨r,j,t,hj,ht⟩ := h.wave hf hn he
  have hF := p.track_field (i.comp j) hf
  have hG := p.offset_field i j t hf
  have hn' : 2 ≤ 4567104*n := by omega
  obtain ⟨W,hr,hw⟩ := hF.weights.extract hn' (ht.trans (Last.wave_le hF hG _ (h.offset_power j t)))
  obtain ⟨Ψ,h1,h2,h3⟩ := (h.descend j).rank_test hf (le_refl _) W hr hw
  refine ⟨Ψ,h1,h2.mono ?_,(Star.antitone_eps ?_).trans h3⟩
  · rw [i.comp_codim,finalCost,add_mul,mul_assoc 142722]
    omega
  · rw [finalCost,add_mul,mul_assoc 142722]
    omega

theorem test :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d N : ℕ} {G : Model d} {f : Regular.Readout G}
      {χ : Z (count G 3)} {U : Split (M G χ)} (_p : Packet G f χ U N),
      2 ≤ N → (∀ x, ‖f x‖ ≤ 1) →
      ∃ Ψ : Regular.Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
        (Regular.observe G Ψ).Cover (C*N^2) ∧ eps (C*N) ≤ ‖Regular.pointPair G f Ψ‖ := by
  obtain ⟨a,ha,H⟩ := flat_moment
  refine ⟨32 + 3*(a + finalCost*a),by omega,?_⟩
  intro d N G f χ U p hn hf
  obtain ⟨s,i,hi,hc,hm⟩ := H p hn hf
  obtain ⟨Ψ,h1,h2,h3⟩ := hi.finish hf (hn.trans (Nat.le_mul_of_pos_left N ha)) hm
  refine ⟨Ψ,h1,h2.mono ?_,(Star.antitone_eps ?_).trans h3⟩
  · have hsq := Nat.pow_le_pow_left (show N+1 ≤ 2*N by omega) 2
    have ht := Nat.mul_le_mul_left (finalCost*a) (Nat.le_self_pow (by decide : 2 ≠ 0) N)
    nlinarith only [hsq,hc,ht]
  · nlinarith only [hn,Nat.zero_le (a*N),Nat.zero_le (finalCost*(a*N))]

#print axioms Flat.finish
#print axioms test
end Cyclic.Sharp.Vertical.Packet
end
