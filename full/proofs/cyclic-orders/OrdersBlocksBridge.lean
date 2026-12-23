import OrdersBlocksDecision

/-! The dimension exponent survives the energy iteration. Only
the number of bounded blocks on a successful branch is charged. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

private lemma block_scale (a s n : ℕ) (hn : 2 ≤ n) :
    s^(s-1)*(a*Regular.index s n^(s-2)+1) ≤
      (s^(s-1)*(a*(2*2^s)^(s-2)+1))*n^(s-2) := by
  have h : Regular.index s n ≤ (2*2^s)*n := by
    unfold Regular.index
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [mul_assoc _ _ (n^_),add_mul,one_mul,mul_assoc a,← mul_pow]
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add (Nat.mul_le_mul_left a (Nat.pow_le_pow_left h _))
    (Nat.one_le_pow _ _ (by omega))

theorem blocks_of_joint {s : ℕ} (hs : 2 ≤ s) (hh : HaarBoundExact (s-1))
    (hq : Balance.Qualitative s) (ht : ∀ {d B : ℕ} {G : Model d}, G.JointCost ⊥ B →
      1 ≤ G.step → Units.Blocks G ((G.step+1)^G.step*(B+1))) :
    Transfer.BlocksPrime s := by
  obtain ⟨a,ha,H⟩ := hh
  obtain ⟨c,hc,hscale⟩ := Regular.scale s a ha
  let C := c + s^(s-1)*(a*(2*2^s)^(s-2)+1)
  refine ⟨C,hc.trans (Nat.le_add_right _ _),?_⟩
  intro n hn
  have he := (eps_le (Nat.mul_le_mul_right n (show c ≤ C from Nat.le_add_right _ _))).trans
    (hscale n hn).2
  have hδ : eps n ≤ 1 := by
    simpa [Sharp.eps] using eps_le (show 0 ≤ n from Nat.zero_le _)
  obtain ⟨ρ,T,P,hρ,hl,hB⟩ := Balance.boost hq.weak (eps_pos n) hδ (eps_pos (C*n))
  have hG (A : Balance.Entry s) :
      Balance.Certified.Generic A (eps n) (eps (C*n)) ρ (a*Regular.index s n^(s-2)) := by
    refine Balance.Certified.generic hs A (Balance.distributed _ _)
      (Balance.counts Balance.distributed _ _) (eps_pos _) hl hB
      (b := eps (a*Regular.index s n)) (by linarith)
      (profile := fun i => a*Regular.index s n^(s-1-i)) ?_
    exact H (Regular.index_ge s n)
  obtain ⟨S,Q,hS,hf⟩ := Balance.Certified.iterate hρ
    (Balance.Certified.step_of_generic Balance.reduction hG)
  refine ⟨S,Q,?_,hf⟩
  intro U hU
  obtain ⟨hj,hstep,hL⟩ := hS U hU
  refine ⟨?_,hstep,hL⟩
  obtain ⟨t,d,J,h₁,h₂,h₃,h₄⟩ := ht hj (by omega)
  refine ⟨t,d,J,h₁,h₂.trans ?_,h₃,h₄⟩
  rw [hstep,show s-1+1 = s by omega]
  exact (block_scale a s n hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

#print axioms blocks_of_joint
end Cyclic.Orders.Nil
end
