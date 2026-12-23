import OrdersTestAverage

/-! Sample an anchor on half the inputs. The pair discrepancy
then bounds the sum of the errors at the other inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable [Nonempty X]

def at_zero (f : X → ℂ) (z : Bool × X) := if z.1 then 1 else f z.2

omit [Nonempty X] in
theorem anchor (f : X → ℂ) :
    (Fintype.card X:ℝ)*(∑ x, ‖f x-1‖^2) ≤ loss (at_zero f) := by
  let D := fun x : Bool × X => ∑ y, ‖at_zero f x - at_zero f y‖^2
  have hh (x : X) : ∑ y, ‖f y-1‖^2 ≤ D (true,x) := by
    unfold D
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _) _
    exact le_of_eq (sum_congr rfl fun y _ => by simp [at_zero,norm_sub_rev (1:ℂ)])
  change _ ≤ ∑ x, D x
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have he := sum_le_sum (s:=univ) (fun x _ => hh x)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  exact he.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _))

theorem bad_mass {f : X → ℂ} {δ : ℝ} (h : 0 ≤ δ) :
    Cube.pr (fun x => δ < ‖f x-1‖) * (Fintype.card X * δ^2) ≤
      ∑ x, ‖f x-1‖^2 := by
  rw [Cube.pr_num,Counting.size,← mul_assoc,div_mul_cancel₀ _ (by positivity),Counting.num_sum,sum_mul]
  exact sum_le_sum fun x _ => by
    split
    · rename_i hx
      rw [one_mul]
      exact pow_le_pow_left₀ h hx.le _
    rw [zero_mul]
    exact sq_nonneg _

theorem mass_bound {f : X → ℂ} {d : ℕ} {δ : ℝ}
    (h : 0 ≤ δ) (he : (d:ℝ) * loss (at_zero f) ≤ 2*(Fintype.card (Bool × X):ℝ)^2) :
    (d:ℝ)*δ^2 * Cube.pr (fun x => δ < ‖f x-1‖) ≤ 8 := by
  have hu := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (bad_mass (f:=f) h)
    (Nat.cast_nonneg (Fintype.card X))).trans (anchor f)) (Nat.cast_nonneg d)).trans he
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card X:ℝ)^2)
  convert hu using 1 <;> ring

#print axioms mass_bound
end Cyclic.Orders.Joint.Test
end
