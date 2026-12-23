import OrdersCornerWordPresent

/-! The same signed word combines the integer coefficients
and the continuous errors. Neither their ranks nor the input
group order enter the cost multiplier. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



variable [Fintype I]

lemma eval_bound {z : I → Fin d → ℤ} (hz : ∀ i j, (z i j).natAbs ≤ 2^n)
    {w : I → ℤ} (hw : cost w ≤ 2^k) (j : Fin d) :
    ((eval z w) j).natAbs ≤ 2^(k+n) := by
  rw [eval,Finset.sum_apply,pow_add]
  apply (Int.natAbs_sum_le _ _).trans
  have h (i) (_ : i ∈ univ) : ((w i • z i) j).natAbs ≤ (w i).natAbs * 2^n := by
    rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hz i j)
  apply (sum_le_sum h).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ hw

lemma norm_bound {z : I → E} (hz : ∀ i, ‖z i‖ ≤ 2^m)
    {w : I → ℤ} (hw : cost w ≤ 2^k) : ‖eval z w‖ ≤ (2:ℝ)^(k+m) := by
  rw [eval,pow_add]
  apply (norm_sum_le _ _).trans
  have h (i) (_ : i ∈ univ) : ‖w i • z i‖ ≤ ((w i).natAbs:ℝ) * 2^m := by
    apply (norm_zsmul_le _ _).trans
    rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hz i) (by positivity)
  apply (sum_le_sum h).trans
  rw [← sum_mul,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)

def Near (π : E →+ V) (P : Fin d → V) (n m : ℕ) (x : V) :=
  ∃ y, IBox n P y ∧ Close π (2^m) (x-y)

theorem combine {π : E →+ V} {P : Fin d → V} {g : I → V}
    (hg : ∀ i, Near π P n m (g i)) {w : I → ℤ} (hw : cost w ≤ 2^k) :
    Near π P (k+n) (k+m) (eval g w) := by
  choose f h₁ h₂ using hg
  choose z hz he using h₁
  choose x hx hh using h₂
  have hc : eval f w = ev P (eval z w) := by
    let B := (NearFour.Anchor.read P).toAddMonoidHom
    have hf : f = fun i => B (z i) := funext fun i => by
      rw [he]
      exact (NearFour.Anchor.read_apply P (z i)).symm
    rw [hf,Menu.eval_map]
    exact NearFour.Anchor.read_apply P _
  refine ⟨_,⟨_,eval_bound hz hw,hc⟩,_,norm_bound hx hw,?_⟩
  rw [← Menu.eval_map]
  simp only [hh,Menu.eval_sub]

#print axioms combine
end Cyclic.Orders.Joint.Corners
end
