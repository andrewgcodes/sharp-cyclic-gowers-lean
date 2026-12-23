import OrdersPoolMass
import OrdersPoolPower

/-! Signed sums of any prescribed length are captured once
the variation per letter is below the reciprocal horizon. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {J : ℝ} {v w : G} {Y : Law G}

lemma variation_add (Y : Law G) (v w : G) :
    variation Y (v+w) ≤ variation Y v + variation Y w := by
  unfold variation
  rw [← Equiv.sum_comp (Equiv.addRight w) (fun y => |Y.mass (y+v)-Y.mass y|),
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  change _ ≤ |Y.mass (x+w+v)-Y.mass (x+w)| + _
  rw [show x+(v+w)=x+w+v by abel]
  exact abs_sub_le _ _ _

lemma variation_neg (Y : Law G) (v : G) : variation Y (-v) = variation Y v := by
  unfold variation
  rw [← Equiv.sum_comp (Equiv.addRight v) (fun y => |Y.mass (y+ -v)-Y.mass y|)]
  exact sum_congr rfl fun x _ => by simp [abs_sub_comm]

lemma variation_nsmul (Y : Law G) (v : G) (k : ℕ) :
    variation Y (k • v) ≤ k*variation Y v := by
  induction k with
  | zero => simp [variation]
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (variation_add ..).trans (add_le_add ih le_rfl)

lemma variation_zsmul (Y : Law G) (v : G) (k : ℤ) :
    variation Y (k • v) ≤ k.natAbs*variation Y v := by
  cases k with
  | ofNat k => simpa using variation_nsmul Y v k
  | negSucc k =>
    rw [Int.negSucc_eq,← Int.natCast_succ,neg_smul,variation_neg,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast]
    exact variation_nsmul _ _ _

lemma variation_sum {I : Type} (s : Finset I) (f : I → G) :
    variation Y (∑ i ∈ s, f i) ≤ ∑ i ∈ s, variation Y (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [variation]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (variation_add ..).trans (add_le_add le_rfl ih)

theorem all_sums {I : Type} [Fintype I] (f : I → G) (c : I → ℤ) {ε : ℝ}
    (hJ : 0 < J) (hy : Y.H ≤ J)
    (h : ∀ i, variation Y (f i) ≤ ε) (hc : (↑(∑ i, (c i).natAbs):ℝ)*ε ≤ 1/3) :
    (∑ i, c i • f i) ∈ atoms Y J - atoms Y J := by
  apply captured hJ hy
  apply (variation_sum _ _).trans
  simp only [Nat.cast_sum,sum_mul] at hc
  exact le_trans (sum_le_sum (fun i _ => (variation_zsmul Y (f i) (c i)).trans
    (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)))) hc

#print axioms all_sums
end Cyclic.Orders.Joint.Pool
end
