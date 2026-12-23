import OrdersRectUnary

/-! Sharp ordered rank, §§4c–4d. The input is the unary decomposition
(4) in the current output space. The result supplies (6) and the
joint error needed when returning from the transposed table. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Ordered Sharp
set_option autoImplicit false

theorem reduce (m r : ℕ) : Reduction m r := by
  refine ⟨3 * budget m, (budget_pos m).trans (Nat.le_mul_of_pos_left _ (by decide)),?_⟩
  intro n d hn H V U Z _ _ _ _ _ _ _ _ _ T A M hT g
  obtain ⟨G,hG,he,hp⟩ := ready g hn hT
  obtain ⟨u,s,hs⟩ := freeze hp
  obtain ⟨L,hr,hL,h₁,h₂,h₃⟩ := pay_four g.W g.dim u s
  have hn' : n ≤ budget m * n := Nat.le_mul_of_pos_left _ (budget_pos m)
  rw [mul_assoc]
  refine ⟨L,hr,G,hG.mono (by omega),he.mono (by omega),
    N₁ g L u s,N₂ g L u s,N₃ g L u s,u,active g u s,?_,?_⟩
  · exact fun a ha => ⟨ha.1,(restore_first g ha L he).mono (by omega)⟩
  · refine (eps_le (by omega : budget m*n ≤ 3*(budget m*n))).trans
      (hs.trans (Cube.pr_mono ?_))
    rintro ⟨p,a,b⟩ ⟨ht,hf⟩
    obtain ⟨ha,hm⟩ := mixed g (a := a) (b := b) (u := u) (s := s)
      (F := G p) ht hf hL h₁ h₂ h₃
    exact ⟨ha,hm.mono (by omega)⟩

#print axioms reduce
end Cyclic.Orders.Rect
end
