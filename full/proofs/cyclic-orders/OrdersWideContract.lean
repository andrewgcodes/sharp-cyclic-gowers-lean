import OrdersWideLength

/-! The contraction is sufficient as long as the bit
scale is bounded by the specified power of the enlargement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}

open NearFour.Mask (slack factor slack_le)
lemma contract {D : ℕ} (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hn : n ≤ t^b) (hd : d ≤ A*n^3) :
    (((D*n:ℕ):ℝ)*d + slack)/(((factor D A * t:ℕ):ℝ)^(8*b)) + 6*slack ≤ 1/100000 := by
  let K := factor D A
  have hK : 2 ≤ K := by unfold K factor;omega
  have hk : (D*n*d+1)*1000000 ≤ (K*t)^(8*b) := by
    have hx : d ≤ A*(t^b)^3 := hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    have hq : 1 ≤ (t^b)^4 := by change 0 < _;positivity
    calc _ ≤ (D*t^b*(A*(t^b)^3)+(t^b)^4)*1000000 := by gcongr
         _ = K*t^(b*4) := by rw [pow_mul];unfold K factor;ring
         _ ≤ K^(8*b)*t^(8*b) := Nat.mul_le_mul
            (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
         _ = _ := (mul_pow K t _).symm
  have hpos : 0 < ((K*t:ℕ):ℝ)^(8*b) := by positivity
  have hq : (((D*n:ℕ):ℝ)*d + slack)/(((K*t:ℕ):ℝ)^(8*b)) ≤ 1/1000000 := by
    rw [div_le_div_iff₀ hpos (by norm_num),one_mul]
    apply le_trans (b:=(((D*n:ℕ):ℝ)*d + 1)*1000000)
    · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl slack_le) (by norm_num)
    exact_mod_cast hk
  exact (add_le_add hq le_rfl).trans (by unfold slack;norm_num)

#print axioms contract
end Cyclic.Orders.Joint.Wide
end
