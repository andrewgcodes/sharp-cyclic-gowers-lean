import SharpLinkTest

/-! Uniform compression for a continuous unit-disk readout on
an arbitrary three-step coordinate model with Haar cube measure. -/
noncomputable section
namespace Cyclic.Sharp
open Coord Vertical Regular
set_option autoImplicit false

theorem haar_tests : HaarTests := by
  obtain ⟨a,ha,hs⟩ := select_packet
  obtain ⟨b,_,ht⟩ := Packet.test
  let r := a * 16
  refine ⟨b*r^2,?_⟩
  intro n hn d G f hf he
  rw [← Star.eps_multiple,mul_comm n] at he
  have hn' : 2 ≤ 16*n := by omega
  obtain ⟨χ,U,⟨p⟩⟩ := hs hn' G f hf he
  obtain ⟨Ψ,h1,h2,h3⟩ := ht p (hn'.trans (Nat.le_mul_of_pos_left _ ha)) hf
  refine ⟨Ψ,h1,h2.mono ?_,(Star.antitone_eps ?_).trans h3⟩
  · rw [← mul_assoc a, mul_pow,← mul_assoc]
  · rw [← mul_assoc a,← mul_assoc b]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b (Nat.le_self_pow (by decide : 2 ≠ 0) r))

#print axioms haar_tests
end Cyclic.Sharp
end
