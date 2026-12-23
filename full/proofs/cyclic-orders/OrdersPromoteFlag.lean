import OrdersPromoteFlagMass
import OrdersPromoteFlagTruncate

/-! Removing the fractional factor costs a fixed power of the input
threshold, with the same enlargement for every auxiliary parameter. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour.Exact Gowers Fraction
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

theorem fractional_fourth : FractionalFourth := by
  intro p m n _ ι _ _ hn hm U c lam Γ Q Q' F phase hp hf hs hQ h
  obtain ⟨W,hw,ht,he⟩ := series n U c lam
  have hu := expect_le_expect (s := univ) fun i _ =>
    upper (by positivity) hw ht he (hp i) (hf i) (hs i) hQ
  have hv := h.trans hu
  rw [← mul_expect,expect_add_distrib,← mul_expect,Fintype.expect_const,mul_add] at hv
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)< (16^m)^3)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<16^m)
  rw [mul_left_comm]
  have hl := main_budget hm hn
  have hh := tail_budget hm hn
  linarith only [hv,hl,hh]

#print FractionalFourth
#check Fraction.truncation
#print axioms Fraction.truncation
#print axioms fractional_fourth
end Cyclic.Orders.Flag
end
