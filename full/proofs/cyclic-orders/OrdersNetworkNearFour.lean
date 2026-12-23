import OrdersNetworkNearFourNoise
import OrdersNetworkNearFourScale

/-! A noise law and a common set of approximate periods for independent
box intersections. The masking length may depend on A, but the number
of draws is chosen using b alone. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

namespace Mask

lemma price {R D F t n d e : ℕ} (ht : t ≤ n) (hr : R+2 ≤ D*n) :
    ((R:ℝ)+2)*e + (↑(F*t):ℝ)*(((R:ℝ)+2)*d+slack) ≤
      ↑((D+F*D+F)*n*(1+e+d*t)) := by
  have hh : (R:ℝ)+2 ≤ (↑(D*n):ℝ) := by exact_mod_cast hr
  apply le_trans (b:=(↑(D*n):ℝ)*e + (↑(F*t):ℝ)*((↑(D*n):ℝ)*d+1))
  · gcongr
    exact slack_le
  suffices D*n*e + F*t*(D*n*d+1) ≤ (D+F*D+F)*n*(1+e+d*t) by exact_mod_cast this
  calc _ = D*n*e + F*D*n*(d*t) + F*t := by ring
       _ ≤ D*n*(1+e+d*t) + F*D*n*(1+e+d*t) + F*n*(1+e+d*t) := by
        apply Nat.add_le_add
        · exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
        exact (Nat.mul_le_mul_left F ht).trans (Nat.le_mul_of_pos_right _ (by omega))
       _ = _ := by ring

end Mask

open Mask

theorem capacity (b : ℕ) (hb : 1 ≤ b) : Capacity b := by
  intro A ha
  obtain ⟨u,hu,hscale⟩ := Mask.length A (8*b) ha
  let D := u*(2*(8*b)+4)+A+2
  let F := Mask.factor D A
  have hf : 2 ≤ F := by unfold F Mask.factor;omega
  refine ⟨D+F*D+F,by omega,?_⟩
  intro t ht
  dsimp only
  let n := t^b
  have htn : t ≤ n := Nat.le_self_pow (by omega) _
  have hn : 1 ≤ n := by omega
  let B := 2^(u*n)
  let R := u*n*(2*(8*b)+4)+A*n
  have hB : 2^n ≤ B := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  have hR : R+2 ≤ D*n := by
    unfold R D
    rw [add_mul,add_mul]
    have h₂ : 2 ≤ 2*n := Nat.le_mul_of_pos_right _ hn
    rw [show u*n*(2*(8*b)+4) = u*(2*(8*b)+4)*n by ring]
    omega
  intro G I _ _ _ _ d d₀ hd he P W
  have hbig : ((R:ℝ)+2)*(d+d₀) < (B:ℝ)*slack := by
    have hp : D*n*(d+d₀)*10000000 < B := enough hn htn hscale hu hd he
    rw [slack,← mul_div_assoc,mul_one,lt_div_iff₀ (by norm_num)]
    exact_mod_cast (Nat.mul_le_mul_right 10000000 (Nat.mul_le_mul_right (d+d₀) hR)).trans_lt hp
  have hL : (2:ℝ) ≤ (↑(F*t):ℝ) := by
    exact_mod_cast hf.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < t))
  have hsmall : (((R:ℝ)+2)*d+slack)/((↑(F*t):ℝ)^(8*b)) + 6*slack ≤ 1/100000 := by
    have hh : (R:ℝ)+2 ≤ (↑(D*n):ℝ) := by exact_mod_cast hR
    apply le_trans _ (Mask.contraction (D:=D) hb ht hd)
    change _ ≤ ((↑(D*n):ℝ)*d+slack)/((↑(F*t):ℝ)^(8*b)) + 6*slack
    gcongr
  have hwidth : B^(2*(8*b)+4)*2^(A*n) ≤ 2^R := by
    unfold R B
    rw [← pow_mul,← pow_add]
  obtain ⟨Z,hZ,hgood⟩ := noise (8*b) (2^(A*n)) B R P W
    (Nat.one_le_two_pow.trans hB) hL slack_pos hwidth hbig hsmall (price htn hR)
  refine ⟨Z,safe Z B,fun m hm hm' => hZ m hm (hm'.trans hB),?_,?_⟩
  · intro v hv j hj
    exact (mem_filter.mp hv).2 j (hj.trans hB)
  let success := fun m : ℕ => Cube.pr (fun a : Fin m → I => ∀ v,
    (∀ i, joint (P (a i)) W (2^(A*n)) v) → v ∈ safe Z B)
  change 99/100 ≤ success (1+8*b)
  rw [Nat.add_comm 1 (8*b)]
  exact hgood

#print axioms capacity

end Cyclic.Orders.NearFour
end
