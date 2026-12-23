import OrdersRadixCutVector

/-! Bound the carry one coordinate at a time, using only the
size of that original coordinate and the digit budget. The real
functional multiplying the carry does not enter. -/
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


def carryCost (n w l : ℕ) : ℝ := 2 + w*((2:ℝ)^n * 2) + l*2

lemma term_sum_bound {a : I → ℝ} {B : ℝ} (ha : ∀ i, |a i| ≤ B) :
    |∑ i, a i| ≤ Fintype.card I * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) fun i _ => ha i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem root_sum_bound (hm : ∀ i, (m i).natAbs ≤ 2^n)
    (h₀ : ∀ a, |W₀ a| ≤ 2) (hw : ∀ i a, |W i a| ≤ 2) (hv : ∀ j a, |V j a| ≤ 2)
    (a : Fin d) : |rootSum m W₀ W V a| ≤ carryCost n (Fintype.card I) (Fintype.card J) := by
  simp only [rootSum,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,carryCost]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (h₀ a) (term_sum_bound ?_)))
    (term_sum_bound (fun j => hv j a)))
  intro i
  rw [abs_mul]
  have hi : |(m i:ℝ)| ≤ (2:ℝ)^n := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast hm i
  exact mul_le_mul hi (hw i a) (abs_nonneg _) (by positivity)

theorem carry_bound (H : Vec d) (hm : ∀ i, (m i).natAbs ≤ 2^n)
    (h₀ : ∀ a, |W₀ a| ≤ 2) (hw : ∀ i a, |W i a| ≤ 2) (hv : ∀ j a, |V j a| ≤ 2)
    (a : Fin d) :
    |rootCarry H m W₀ W V a| ≤ |H a| + carryCost n (Fintype.card I) (Fintype.card J) := by
  rw [rootCarry,Pi.sub_apply]
  exact (abs_sub _ _).trans (add_le_add le_rfl (root_sum_bound hm h₀ hw hv a))

#print axioms term_sum_bound
#print axioms root_sum_bound
#print axioms carry_bound

end Cyclic.Orders.Joint.Radix
end
