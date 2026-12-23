import OrdersStarWalk

/-! A star word at each written endpoint gives a word on the
actual grid, with length bounded by the two separate budgets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] {n m : ℕ}

def grid (w : J → ℤ) (u : J → I → ℤ) (z : J × I) := w z.1 * u z.1 z.2

lemma eval_grid (w : J → ℤ) (u : J → I → ℤ) (f : J × I → V) :
    eval f (grid w u) = eval (fun j => eval (fun i => f (j,i)) (u j)) w := by
  simp only [eval,grid,Fintype.sum_prod_type,mul_smul,smul_sum]

omit [Fintype I] [Fintype J] in
lemma grid_domain {A : J × I → Prop} {u : J → I → ℤ} {w : J → ℤ}
    (h : ∀ j, w j ≠ 0 → Supported (fun i => A (j,i)) (u j)) :
    Supported A (grid w u) := by
  rintro ⟨j,i⟩ hji
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hji
  exact h j h₁ i h₂

lemma grid_cost (w : J → ℤ) (u : J → I → ℤ)
    (hw : cost w ≤ 2^n) (hu : ∀ j, cost (u j) ≤ 2^m) :
    cost (grid w u) ≤ 2^(n+m) := by
  simp only [cost,grid,Fintype.sum_prod_type,Int.natAbs_mul,← mul_sum]
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ hw)
  rw [cost,sum_mul]
  exact sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (hu j))

lemma eval_constant (w : J → ℤ) (v : V) :
    eval (fun _ => v) w = (∑ j, w j) • v := by rw [eval,sum_smul]

lemma grid_zero {u : J → I → ℤ} (h : ∀ j, ∑ i, u j i = 0)
    (w : J → ℤ) (f : J → V) : eval (fun z : J × I => f z.1) (grid w u) = 0 := by
  rw [eval_grid]
  simp only [eval_constant,h,zero_smul]
  simp

omit [Fintype I] [Fintype J] in
lemma grid_sub (u v : J → I → ℤ) (w : J → ℤ) :
    grid w (u-v) = grid w u - grid w v := by
  funext z
  simp only [grid,Pi.sub_apply,mul_sub]

#print axioms eval_grid
#print axioms grid_cost
end Cyclic.Orders.Joint.Menu
end
