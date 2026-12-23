import SharpLinkMoment
import SharpControlAverageDefs
import SharpDenomPrimitiveSkew
import SharpNetworkCocyclePeriod
import SharpPartnersE2

/-! The real projection of the second extension bounds the last
alternating form. A second use of the moment estimate then works
entirely in directions which pair trivially with the ambient space. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord
open scoped Classical Matrix
set_option autoImplicit false

theorem obstruction_rank :
    ∃ C : ℕ, ∀ {d N s n : ℕ} {G : Model d} {f : Regular.Readout G}
      {χ : Z (count G 3)} {U : Split (M G χ)} (p : Packet G f χ U N)
      (i : Primitive (count G 1) s), p.Good i → (∀ x, ‖f x‖ ≤ 1) → 2 ≤ n →
      eps n ≤ p.moment i → Nil.rankOn i.K (obstructionRat G χ p.origin) ≤ C*n := by
  obtain ⟨C,H⟩ := Lifted.E2.capture
  refine ⟨C,?_⟩
  intro d N s n G f χ U p i hi hf hn h
  obtain ⟨τ,g,hm,hs,_,hτ,hper⟩ := signal_cocycle G χ U p i hi.radical hi.passive
  rw [← neg_skew_rank G χ p.origin i hi.passive]
  exact (H hn (p.data hf) (hi.gauge hf) hper h).1 g _ hm hs hτ

theorem flat_moment :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d N : ℕ} {G : Model d} {f : Regular.Readout G}
      {χ : Z (count G 3)} {U : Split (M G χ)} (p : Packet G f χ U N),
      2 ≤ N → (∀ x, ‖f x‖ ≤ 1) →
      ∃ (s : ℕ) (i : Primitive (count G 1) s), p.Flat i ∧
        Nil.codim i.K ≤ C*N^2 ∧ eps (C*N) ≤ p.moment i := by
  obtain ⟨a,ha,hcut⟩ := moment_cut
  obtain ⟨b,hb⟩ := obstruction_rank
  refine ⟨6+3*a+b*a,by omega,?_⟩
  intro d N G f χ U p hn hf
  obtain ⟨T,hT,hcod,hz⟩ := p.centre
  obtain ⟨s,i,_,hi,hco,hs⟩ := hcut p hn hf T hT hz
  have hr := hb p i hi hf (hn.trans (Nat.le_mul_of_pos_left N ha)) hs
  obtain ⟨V,hV,hv,hzero⟩ := Nil.one_more i.K (obstructionRat G χ p.origin)
  obtain ⟨r,j,hj,hj',hco',hs'⟩ := hcut p hn hf V (hV.trans hi.passive)
    (fun z h => hi.middle z (hV h))
  refine ⟨r,j,⟨hj'.passive,hj'.middle,fun z h => hzero z (hj h)⟩,?_,
    (Star.antitone_eps (Nat.mul_le_mul_right N ?_)).trans hs'⟩
  · have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) N
    have htop := Nat.mul_le_mul_left (b*a) hsq
    nlinarith only [hcod,hco,hr,hv,hco',hsq,htop]
  · omega

#print axioms obstruction_rank
#print axioms flat_moment
end Cyclic.Sharp.Vertical.Packet
end
