import OrdersWideContract

/-! The common noise law handles all translations from
each successful intersection, with total entropy controlled by the
shared rank plus the private rank times the enlargement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}

open Cyclic.Orders.NearFour.Mask

theorem finite (b : ℕ) (hb : 1 ≤ b) : Noise b := by
  intro A ha
  let D := (2*(8*b)+4)+A+2
  let F := Mask.factor D A
  have hf : 2 ≤ F := by unfold F Mask.factor;omega
  obtain ⟨N,hN⟩ := duration D A
  refine ⟨D+F*D+F,N,by omega,?_⟩
  intro n t hN' ht htn hnt
  have hn : 1 ≤ n := by omega
  let B := 2^n
  let R := n*(2*(8*b)+4)+A*n
  have hB : 2^n ≤ B := le_rfl
  have hR : R+2 ≤ D*n := by
    unfold R D
    rw [add_mul,add_mul,mul_comm n (2*(8*b)+4)]
    omega
  intro G I _ _ _ _ d d₀ hd he P W
  have hbig : ((R:ℝ)+2)*(d+d₀) < (B:ℝ)*slack := by
    have hp : D*n*(d+d₀)*10000000 < B := hN hN' hn hd he
    rw [slack,← mul_div_assoc,mul_one,lt_div_iff₀ (by norm_num)]
    exact_mod_cast (Nat.mul_le_mul_right 10000000 (Nat.mul_le_mul_right (d+d₀) hR)).trans_lt hp
  have hL : (2:ℝ) ≤ (↑(F*t):ℝ) := by
    exact_mod_cast hf.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < t))
  have hsmall : (((R:ℝ)+2)*d+slack)/((↑(F*t):ℝ)^(8*b)) + 6*slack ≤ 1/100000 := by
    have hh : (R:ℝ)+2 ≤ (↑(D*n):ℝ) := by exact_mod_cast hR
    apply le_trans _ (contract (D:=D) hb ht hnt hd)
    change _ ≤ ((↑(D*n):ℝ)*d+slack)/((↑(F*t):ℝ)^(8*b)) + 6*slack
    gcongr
  have hwidth : B^(2*(8*b)+4)*2^(A*n) ≤ 2^R := by
    unfold R B
    rw [← pow_mul,← pow_add]
  obtain ⟨Z,hZ,hgood⟩ := noise (8*b) (2^(A*n)) B R P W
    (Nat.one_le_two_pow.trans hB) hL slack_pos hwidth hbig hsmall (price htn hR)
  refine ⟨Z,Mask.safe Z B,fun m hm hm' => hZ m hm (hm'.trans hB),?_,?_⟩
  · intro v hv j hj
    exact (mem_filter.mp hv).2 j (hj.trans hB)
  let success := fun m : ℕ => Cube.pr (fun a : Fin m → I => ∀ v,
    (∀ i, joint (P (a i)) W (2^(A*n)) v) → v ∈ Mask.safe Z B)
  change 99/100 ≤ success (1+8*b)
  rw [Nat.add_comm 1 (8*b)]
  exact hgood

#print axioms finite
end Cyclic.Orders.Joint.Wide
end
