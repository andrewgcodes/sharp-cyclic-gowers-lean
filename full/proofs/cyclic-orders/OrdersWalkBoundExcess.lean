import OrdersWalkBoundPrecision

/-! The horizontal entropy itself can be charged to
the quadratic budget. Use the zero projection for the final
packing, keeping all shifts available. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



lemma entropy_small (hn : 1 ≤ n) (hl : l ≤ n^2)
    (hx : mulBase 1*n ≤ (2^u)^2) :
    (l:ℝ)+1 + margin u ≤ (width u:ℝ)/10 := by
  let x : ℝ := 2^u
  have ht : (100:ℝ) ≤ x := by unfold x;exact_mod_cast minimum hn hx
  have hp : 0 < x := by dsimp [x];positivity
  have ha : (100:ℝ)*n ≤ x^2 := by
    have hh : 100*n ≤ (2^u)^2 :=
      (Nat.mul_le_mul_right _ (by unfold mulBase;norm_num : 100 ≤ mulBase 1)).trans hx
    unfold x
    exact_mod_cast hh
  have hb : (l:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hl
  have hc := pow_le_pow_left₀ (by positivity) ha 2
  have hd := mul_le_mul_of_nonneg_right ht (show 0 ≤ x^3 by positivity)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hn'
  rw [margin_eq,width]
  push_cast
  change _ + x^3/4 ≤ x^4/10
  linarith only [hb,hc,hd,hh]

lemma small_exp (hm : 10 ≤ m) :
    4*Real.exp (2*((m:ℝ)/10)) < (2:ℝ)^m := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hh := NearFour.Metric.Record.exp_dyadic (x:=2*((m:ℝ)/10)) (n:=m-3)
    (by rw [Nat.cast_sub (by omega)];push_cast;linarith)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by norm_num))
  calc
    _ < (2:ℝ)^3*2^(m-3) := by gcongr;norm_num
    _ = (2:ℝ)^m := by rw [← pow_add,Nat.add_sub_of_le (by omega : 3 ≤ m)]

#print axioms entropy_small
#print axioms small_exp
end Cyclic.Orders.Joint.Walks
end
