import SharpLinkPacket

/-! Signed concentration and the associated common rational radical. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory Module
open scoped Classical
set_option autoImplicit false

theorem select_packet :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d n : ℕ}, 2 ≤ n → ∀ (G : Model d) (f : Regular.Readout G),
      (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖Regular.fourth G f‖ →
      ∃ (χ : Z (count G 3)) (U : Split (M G χ)), Nonempty (Packet G f χ U (C*n)) := by
  obtain ⟨a,ha⟩ := Star.concentration
  obtain ⟨b,hb⟩ := Mode.I_edge
  refine ⟨2*(a*3)+2*(b*12)+4,by omega,?_⟩
  intro d n hn G f hf h
  obtain ⟨χ,hχ⟩ := top_selection G f hf hn h
  let U := Split.choose (M G χ)
  have hm := f.continuous.measurable
  obtain ⟨hp,hi,hl,_,hh⟩ := Mode.I_data G χ U hm hf
  rw [← Mode.I_re G χ U hm hf] at hχ
  let low := fun x y : Ext U.active => Nil.rankOn (Mrat G χ).ker
    (form G (rat x.label - rat y.label)) ≤ (b*12)*n
  have hedge : ∀ᵐ z ∂Star.law (Ext.μ U.active), ¬low z.1 (z.1+z.2.1) →
      ‖Mode.I G f χ U z‖ ≤ eps (4*(3*n))*Star.bound (Mode.p G f χ U) z := by
    refine ae_of_all _ fun z hz => hb G χ U f.continuous hf (by omega) z ?_
    rw [show b*(4*(3*n)) = (b*12)*n by ring]
    exact lt_of_not_ge hz
  obtain ⟨η,L,D,hL,hd,hD,hmass,hs,hsig,_⟩ := ha (by omega) hp hi hl hχ hh low hedge
  have hne : D.Nonempty := by
    by_contra! hempty
    rw [hempty,setIntegral_empty] at hmass
    exact (not_lt_of_ge hmass) (by unfold eps; positivity)
  rw [← mul_assoc] at hd
  refine ⟨χ,U,packet_of_labels G f χ U hD hL hd (b := b*12) η hs hne ?_⟩
  refine le_trans ?_ (hsig D (Set.Subset.refl _) hD)
  apply le_trans _ (mul_le_mul_of_nonneg_left hmass (by unfold eps; positivity))
  rw [← Star.eps_product]
  apply Star.antitone_eps
  rw [add_mul, mul_assoc a 3 n]
  omega

namespace Packet
variable {d N : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} (p : Packet G f χ U N)

theorem centre :
    ∃ T : Submodule ℚ (VecQ (count G 1)), T ≤ (Mrat G χ).ker ∧
      Nil.codim T ≤ N+2*N^2 ∧ ∀ x ∈ T, ∀ z ∈ p.span, ∀ y, form G z x y = 0 := by
  have hd : Nil.codim (Mrat G χ).ker ≤ N := by
    rw [Nil.codim,Mrat_codim]
    exact p.active
  have hs : ∑ i, Nil.rankOn (Mrat G χ).ker (form G (p.basis i).val) ≤ N*N := by
    apply le_trans (Finset.sum_le_sum (fun i _ => p.ranks i))
    simpa using Nat.mul_le_mul_right N p.size
  obtain ⟨T,hT,hb,hz⟩ := Nil.central_by_one _ p.basis (form G) hd hs
  exact ⟨T,hT,hb.trans (by nlinarith only [Nat.mul_le_mul_left N p.size]),hz⟩

#print axioms centre
end Packet

#print axioms select_packet
end Cyclic.Sharp.Vertical
end
