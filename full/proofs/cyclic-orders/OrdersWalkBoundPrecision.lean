import OrdersSpreadTables
import OrdersPromoteNearFourRecord
import OrdersOrderedAtom

/-! At the longer walk scale simultaneous translations can
have error less than the reciprocal of the number of generators.
Only quadratic rank is needed at this step. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



def width (u : ℕ) := ((2:ℕ)^u)^4
def penalty (u : ℕ) : ℝ := 1/(16*width u)

lemma penalty_pos (u : ℕ) : 0 < penalty u := by
  have h : 0 < (width u:ℝ) := Nat.cast_pos.mpr (by unfold width;positivity)
  unfold penalty
  positivity

lemma width_penalty (u : ℕ) : (width u:ℝ)*(4*penalty u) ≤ 1/4 := by
  have h : 0 < (width u:ℝ) := Nat.cast_pos.mpr (by unfold width;positivity)
  unfold penalty
  field_simp
  norm_num

lemma minimum (hn : 1 ≤ n) (hx : mulBase 1*n ≤ (2^u)^2) :
    100 ≤ (2:ℕ)^u := by
  have hh := NearFour.Metric.Record.base_large (A:=1) le_rfl
  by_contra! hu
  have h := Nat.pow_le_pow_left hu.le 2
  have he : mulBase 1 ≤ (2^u)^2 := (Nat.le_mul_of_pos_right _ hn).trans hx
  omega

lemma moves_margin (hj : j+1 = 16*u) (hx : 100 ≤ (2:ℕ)^u) :
    margin u ≤ 2^j * penalty u ^ 2 / 2 := by
  have h₁ : (100:ℝ) ≤ (2:ℝ)^u := by exact_mod_cast hx
  have he : (2:ℝ)^j * 2 = ((2:ℝ)^u)^16 := by
    rw [← pow_succ,hj,Nat.mul_comm,pow_mul]
  have h₅ : (256:ℝ) ≤ ((2:ℝ)^u)^5 :=
    (by norm_num : (256:ℝ) ≤ 100^5).trans (pow_le_pow_left₀ (by norm_num) h₁ _)
  have hm := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ ((2:ℝ)^u)^11)
  rw [margin_eq,penalty,width]
  push_cast
  rw [show (2:ℝ)^j = ((2:ℝ)^u)^16/2 by linarith only [he]]
  field_simp
  nlinarith only [hm,h₅]

#print axioms moves_margin
end Cyclic.Orders.Joint.Walks
end
