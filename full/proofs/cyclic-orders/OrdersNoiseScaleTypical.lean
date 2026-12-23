import OrdersNoiseScaleRate

/-! At dyadic scale n, typical intersections have a common
set of points carrying many near-relations. The price is
linear in n times the weighted rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}
variable {A D b t : ℕ}


lemma relations.mono {X : α → G} {S : α → Prop} {H' J' : ℝ}
    (h : relations π B M H J X S) (hh : H ≤ H') (hj : J ≤ J') :
    relations π B M H' J' X S := by
  intro k hk hk' l hl hl' v hv D h₀ hd
  apply (h k hk hk' l hl hl' v hv D h₀ (fun w hw he => hd w hw (he.mono hh))).trans
  gcongr

theorem typical (b A : ℕ) (hb : 1 ≤ b) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G I α : Type} [AddCommGroup G] [Fintype I] [Nonempty I] [Fintype α] {r d e : ℕ},
      r ≤ 2^(A*n) → d ≤ A*n^3 → e ≤ A*n^4 →
    ∀ (π : Vec r →+ G) (P : I → Fin d → G) (W : Fin e → G) (X : α → G),
    ∃ S, (99/100 ≤ Cube.pr (fun a : Fin (8*b+1) → I => ∀ u,
      (∀ j, near π (P (a j)) W (2^(A*n)) (2^(A*n)) (X u)) → S u)) ∧
      relations π (2^n) (2^n) (2^(C*n)) ↑(C*n*(1+e+d*t)) X S := by
  obtain ⟨D,C,N,hC,htune⟩ := tune b A hb
  refine ⟨28+A+D+A+C,N,by omega,?_⟩
  intro n t hN ht ht' hn G I α _ _ _ _ r d e hr hd he π P W X
  obtain ⟨T,R,L,hR,h⟩ := htune hN ht ht' hn hd he
  obtain ⟨S,hS,hh⟩ := metric h Nat.one_le_two_pow π P W (2^(A*n)) X
  refine ⟨S,hS,hh.mono ((noise_radius (by omega : 1 ≤ n) hr hR h.width).trans ?_) ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (Nat.le_add_right _ _))
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n (Nat.le_add_left _ _)))

#print axioms typical

end Cyclic.Orders.Joint.Smoothed
end
