import OrdersClockReadReadout

/-! All row coordinates use the same integer radix
list. The residual integer coordinates have linear bit length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}



open Menu (eval)
open NearFour.Anchor (realZ)

theorem residual_bound {x c : ℝ} {P : Fin r → ℝ} {z : Fin r → ℤ} {u : ℤ}
    (hr : r ≤ n) (hx : |x| ≤ (2:ℝ)^b) (hc : |c| ≤ 1)
    (hP : ∀ i, |P i| ≤ 1) (hz : ∀ i, (z i).natAbs ≤ 2^n)
    (h : x = c + eval P z + u) :
    u.natAbs ≤ 2^(2*n+b+2) := by
  have h₁ : |eval P z| ≤ (2:ℝ)^(2*n) := by
    have hi (i : Fin r) (_ : i ∈ univ) : |z i • P i| ≤ (2:ℝ)^n := by
      rw [zsmul_eq_mul,abs_mul,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      exact (mul_le_of_le_one_right (by positivity) (hP i)).trans (by exact_mod_cast hz i)
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hi).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.trans Nat.lt_two_pow_self.le) (by positivity)
  have h₂ : |(u:ℝ)| ≤ (2:ℝ)^(2*n+b+2) := by
    rw [show (u:ℝ)=x-(c+eval P z) by linarith only [h]]
    apply (abs_sub _ _).trans
    apply (add_le_add hx ((abs_add_le _ _).trans (add_le_add hc h₁))).trans
    rw [pow_add (2:ℝ) (2*n+b) 2]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*n+b),
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show b ≤ 2*n+b by omega),
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2*n ≤ 2*n+b by omega)]
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at h₂
  exact_mod_cast h₂

#print axioms residual_bound
end Cyclic.Orders.Joint.Digits
end
