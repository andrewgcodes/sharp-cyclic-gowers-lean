import OrdersWindowPartition

/-! The total expected rejected mass is bounded without
any dependence on the least positive probability. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



variable {π : Z → I → X} {B : ℝ}

def ample (π : Z → I → X) (B : ℝ) (D : X → Prop) (f : X → V)
    (z : Z) (v : V) := mass π (fibre D f v) z ≤ B * pr (fibre D f v)

def kept (π : Z → I → X) (B : ℝ) (D : X → Prop) (f : X → V)
    (z : Z) (i : I) := D (π z i) ∧ ample π B D f z (f (π z i))

omit [Fintype Z] [Nonempty Z] in
theorem accounting (π : Z → I → X) (B : ℝ) (D : X → Prop) (f : X → V) (z : Z) :
    pr (kept π B D f z) + (∑ v, overload π B (fibre D f v) z) = mass π D z := by
  change pr (fun i => (D ∘ π z) i ∧ ample π B D f z ((f ∘ π z) i)) + _ = pr (D ∘ π z)
  rw [split_on (D ∘ π z) (f ∘ π z),← partition (D ∘ π z) (f ∘ π z),← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  change (if ample π B D f z v then mass π (fibre D f v) z else 0) + _ =
    mass π (fibre D f v) z
  unfold ample overload
  split
  next h => rw [if_neg (not_lt.mpr h),add_zero]
  next h => rw [if_pos (lt_of_not_ge h),zero_add]

theorem Trial.trim (h : Trial π r) (hr : 0 ≤ r) (B : ℝ) (D : X → Prop) (f : X → V) :
    B * (Law.unif Z).avg (fun z => ∑ v, overload π B (fibre D f v) z) ≤
      pr D + size V * r := by
  rw [Law.avg_sum,mul_sum]
  apply (sum_le_sum (s:=univ) (fun i _ => h.charge hr B (fibre D f i))).trans_eq
  rw [sum_add_distrib,partition,sum_const,card_univ,nsmul_eq_mul]
  rfl

#print axioms accounting
#print axioms Trial.trim
end Cyclic.Orders.Joint.Window
end
