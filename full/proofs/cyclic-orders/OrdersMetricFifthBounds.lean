import OrdersMetricFifthReadout

/-! The bound on the top lift is polynomial at any
fixed set of allowed bit exponents. No axis length occurs in
this estimate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

open Cyclic.Orders.Joint.Response.Scale (room horizon)
open Gowers
open Gowers.Glue (unit)
open Return.Anchored (Plan)
open Return.Anchored.Plan (top)
open Return.Anchored.Plan.Packet (topRadius)


theorem radius_price {d r h q w t m a : ℕ}
    (hd : d ≤ 2^h) (hr : r ≤ 2^h) (hq : q ≤ 2^(3*w)) :
    topRadius r d q w t m (2^a) ≤ 2^(3*w+h+20*t+w+m+a+8) := by
  let s := 3*w+h+20*t+w+m+a+5
  have h₁ : (q:ℝ)*2^(m+3) ≤ 2^s := by
    have hh : (q:ℝ) ≤ 2^(3*w) := by exact_mod_cast hq
    apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^(m+3))).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold s;omega)
  have h₂ : (q:ℝ)*(d*(((((2^t)^2)^10:ℕ):ℝ)*2^w)) ≤ 2^s := by
    have hh : (q:ℝ) ≤ 2^(3*w) := by exact_mod_cast hq
    have hj : (d:ℝ) ≤ 2^h := by exact_mod_cast hd
    push_cast
    apply (mul_le_mul hh (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity) (by positivity)).trans
    simp only [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold s;omega)
  have h₃ : (r:ℝ)*2^a ≤ 2^s := by
    have hh : (r:ℝ) ≤ 2^h := by exact_mod_cast hr
    apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^a)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold s;omega)
  unfold topRadius
  rw [show 3*w+h+20*t+w+m+a+8=s+3 by unfold s;omega, pow_add _ s]
  linarith only [h₁,h₂,h₃,show (0:ℝ) ≤ 2^s by positivity]

#print axioms radius_price

end Cyclic.Orders.Joint.Response
end
