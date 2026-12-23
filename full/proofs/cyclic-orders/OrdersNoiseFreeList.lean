import OrdersNoiseFreeGenerate

/-! A common signed generating list with the full short
relation count. All constants and the bit threshold precede
the choice of group, labels and tested set. -/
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
variable {X : α → G} {S : α → Prop}


theorem list_bound (b A : ℕ) (hb : 1 ≤ b) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G I α : Type} [AddCommGroup G] [Fintype I] [Nonempty I] [Fintype α] {r d e : ℕ},
      r ≤ 2^(A*n) → d ≤ A*n^3 → e ≤ A*n^4 →
    ∀ (π : Vec r →+ G) (P : I → Fin d → G) (W : Fin e → G) (X : α → G),
    ∃ (k : ℕ) (v : Fin k → α),
      k ≤ 2*(C*n*(1+e+d*t)) ∧ Free π (2^(C*n)) (X ∘ v) ∧
      (2^n)^k ≤ 2^(3*(C*n*(1+e+d*t)))*(patch π (2^(C*n)) (X ∘ v) (2^n)).card ∧
      99/100 ≤ Cube.pr (fun a : Fin (8*b+1) → I => ∀ u,
        (∀ j, near π (P (a j)) W (2^(A*n)) (2^(A*n)) (X u)) →
        Covers π (2^(C*n)) (X ∘ v) (X u)) := by
  obtain ⟨C,N,hC,h⟩ := typical b A hb
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.1 (Extract.eventually_small (2*C*(1+A+A)+1) 5)
  refine ⟨C,max N N',hC,?_⟩
  intro n t hn ht htn hnt G I α _ _ _ _ r d e hr hd he π P W X
  have hp : 0 < n := by omega
  obtain ⟨S,hS,hh⟩ := h (by omega) ht htn hnt hr hd he π P W X
  have hm : 2 ≤ (2:ℕ)^n := Nat.le_self_pow hp.ne' _
  have hu : 2*(C*n*(1+e+d*t)) < 2^n := by
    calc _ ≤ 2*(C*n*((1+A+A)*n^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
           (Wide.rank hp htn hd he))
         _ = 2*C*(1+A+A)*n^5 := by ring
         _ < (2*C*(1+A+A)+1)*n^5 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
         _ ≤ _ := hN' n (by omega)
  obtain ⟨k,v,hk,_,hf,hv,hp'⟩ := generate hh (by positivity) hm hu
  exact ⟨k,v,hk,hf,hp',hS.trans (Cube.pr_mono fun a ha u he => hv u (ha u he))⟩

#print axioms list_bound

end Cyclic.Orders.Joint.Smoothed
end
