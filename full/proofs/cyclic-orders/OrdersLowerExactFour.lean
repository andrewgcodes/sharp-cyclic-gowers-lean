import OrdersLowerExactFourFreeze

/-! Asymmetric skew test at a prescribed first-slot precision. The
outer radius and the two polynomial budgets are independent of D.
No primality or additional lower bound on the modulus is needed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open HallProof
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem hall : Hall := by
  intro A hA
  refine ⟨200000*A,by omega,?_⟩
  intro D hD
  refine ⟨D+200000*A,by omega,?_⟩
  intro t ht p m r _ f γ χ Z T s₁ s₂ E hf hr hh
  let n := A*t^8
  have hn : 2 ≤ n := ht.trans ((Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) t).trans
    (Nat.le_mul_of_pos_left _ hA))
  obtain ⟨q,hq,hb,E',hE',hpos,hall⟩ :=
    HallProof.freeze hn hf (hr.trans (passive_budget ht)) hh (D*t^10)
  have h₁ : n+1+16*width n ≤ 200000*A*t^8 := by
    rw [Nat.mul_assoc]
    exact (width_budget hn).1
  have h₂ : eps (200000*A*t^8) ≤ eps (width n+width n) := by
    rw [Nat.mul_assoc]
    exact eps_le (width_budget hn).2.1
  have h₃ := eps_le (first_budget (D := D) hA ht)
  refine ⟨q,hq,hb.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_left _ (n+1)).trans h₁)),E',hE',(eps_le h₁).trans hpos,?_,?_,?_⟩
  · intro h he
    exact weaken (hall h he _ (.inl rfl)) h₃ h₂ le_rfl
  · intro h he
    exact weaken (hall h he _ (.inr (.inl rfl))) h₃ h₂ le_rfl
  intro z hz
  obtain ⟨h,he⟩ := Cube.pr_exists ((eps_pos _).trans_le hpos)
  exact weaken (hall h he z (.inr (.inr (small_mono hz h₂)))) h₃ h₂ le_rfl

#print axioms hall
end Cyclic.Orders.NearFour.Exact
end
