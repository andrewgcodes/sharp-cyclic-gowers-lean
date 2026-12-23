import OrdersRadixCarryDepth

/-! Adding a fixed number of places per root coordinate preserves
the cubic total depth. The bound includes two units of clearance
on every corrected side. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
open ArrayLift (Whole)
variable {d n U : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {m : I → ℤ} {H D₀ W₀ : Vec d}
  {D W : I → Vec d} {E V : J → Vec d}
open ArrayLift (DyadicBound)
variable {A B : ℕ} {depth : Fin d → ℕ}


def totalDepth (depth : Fin d → ℕ) := ∑ a, (depth a + 1)

lemma carry_depth_sum (U l : ℕ) (depth : Fin d → ℕ) :
    totalDepth (fun a => carryDepth U l (depth a)) =
      totalDepth depth + d*(carryRate U l+4) := by
  unfold totalDepth
  have he (a : Fin d) : carryDepth U l (depth a) + 1 =
      (depth a + 1) + (carryRate U l+4) := by unfold carryDepth; omega
  simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_add]

theorem carry_budget (hn : 1 ≤ n) (hd : d ≤ A*n) (ht : totalDepth depth ≤ B*n^3)
    (U l : ℕ) :
    totalDepth (fun a => carryDepth U l (depth a)) ≤
      (B + A*(carryRate U l+4))*n^3 := by
  have hn' : n ≤ n^3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hn (show 1 ≤ 3 by decide))
  have h : d ≤ A*n^3 := hd.trans (Nat.mul_le_mul_left A hn')
  rw [carry_depth_sum,add_mul B,mul_right_comm A (carryRate U l+4)]
  exact Nat.add_le_add ht (Nat.mul_le_mul_right _ h)

theorem cut_budget_root (hn : 1 ≤ n) (hd : d ≤ A*n) (ht : totalDepth depth ≤ B*n^3)
    (hi : Fintype.card I ≤ U*n^2) (hm : ∀ i, (m i).natAbs ≤ 2^n)
    (hh : ∀ a, |H a| ≤ ((2:ℝ)^n)^(depth a))
    (hr : Nil.integral (H - rootSum m D₀ D E))
    {a₀ : ℝ} {a : I → ℝ} {b : J → ℝ} (h₀ : |a₀| ≤ 1)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
    let J₀ := rootCarry H m (cutVec a₀ D₀) (fun i => cutVec (a i) (D i))
      (fun j => cutVec (b j) (E j))
    let depth' := fun l => carryDepth U (Fintype.card J) (depth l)
    Nil.integral J₀ ∧ (∀ l, |J₀ l| + 2 ≤ ((2:ℝ)^n)^(depth' l)) ∧
      totalDepth depth' ≤ (B + A*(carryRate U (Fintype.card J)+4))*n^3 :=
  ⟨carry_integral hr (cut_integral _ _) (fun i => cut_integral (a i) (D i)) (fun j => cut_integral (b j) (E j)),
    carry_depth hn hi hm (cut_bound h₀ _) (fun i => cut_bound (ha i) _)
      (fun j => cut_bound (hb j) _) hh,
    carry_budget hn hd ht _ _⟩

#print axioms carry_depth_sum
#print axioms carry_budget
#print axioms cut_budget_root

end Cyclic.Orders.Joint.Radix
end
