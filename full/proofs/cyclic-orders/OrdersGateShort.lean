import OrdersTestDyadic
import OrdersCoefficientsNearFourPhase

/-! Short sums of uniformly small errors are uniquely
determined by their residues. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour.Metric (quotient quot_int residue_unique)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J k s n : ℕ} {A : I → Z m} {z : W → I} {o : I}

lemma eval_abs {f : I → ℝ} {R : ℝ} (h : ∀ i, |f i| ≤ R) (w : I → ℤ) :
    |eval f w| ≤ cost w * R := by
  rw [eval,cost,Nat.cast_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul,abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

lemma eval_small {f : I → ℝ} (h : ∀ i, |f i| ≤ eps s) (hs : n+2 ≤ s)
    {w : I → ℤ} (hw : cost w ≤ 2^n) : |eval f w| ≤ 1/4 := by
  have hc : (cost w:ℝ) ≤ 2^n := by exact_mod_cast hw
  refine (eval_abs h w).trans ((mul_le_mul hc (eps_le hs) (eps_pos _).le
    (by positivity)).trans_eq ?_)
  rw [eps,pow_add]
  field_simp
  ring

lemma unique_short {a b : ℝ} (ha : |a| ≤ 1/4) (hb : |b| ≤ 1/16)
    (he : quotient a = quotient b) : a = b := by
  apply residue_unique he
  linarith only [abs_sub a b,ha,hb]

lemma center_eq {a b : ℝ} (h : quotient a = quotient b) (hb : |b| ≤ 1/16) :
    a - round a = b := by
  apply residue_unique
  · rw [map_sub,quot_int,sub_zero,h]
  linarith only [abs_sub (a-round a) b,abs_sub_round a,hb]

#print axioms eval_small
#print axioms center_eq
end Cyclic.Orders.Joint.Test
end
