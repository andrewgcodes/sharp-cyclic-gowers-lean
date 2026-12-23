import OrdersStarGrid

/-! Factoring the actual tensor of a zero-mass displacement
does not require extending the chart off its support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I J A B : Type} [Fintype I] [Fintype J]

def leftMul (y : B → ℝ) : (A → ℝ) →+ (A × B → ℝ) where
  toFun := fun x => times x y
  map_zero' := by ext; simp [times]
  map_add' := by intros;ext;simp [times,add_mul]

def rightMul (x : A → ℝ) : (B → ℝ) →+ (A × B → ℝ) where
  toFun := fun y => times x y
  map_zero' := by ext; simp [times]
  map_add' := by intros;ext;simp [times,mul_add]

lemma left_sum (X : I → A → ℝ) (y : B → ℝ) (u : I → ℤ) :
    eval (fun i => times (X i) y) u = times (eval X u) y :=
  eval_map (leftMul y) X u

lemma right_sum (x : A → ℝ) (Y : I → B → ℝ) (u : I → ℤ) :
    eval (fun i => times x (Y i)) u = times x (eval Y u) :=
  eval_map (rightMul x) Y u

lemma sum_pull {C : Type} (e : C → A) (Z : I → A → ℝ) (u : I → ℤ) :
    eval (fun i => pull e (Z i)) u = pull e (eval Z u) := by
  funext j
  simp only [eval,pull,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]

theorem grid_tensor (X : I → A → ℝ) (Y : J → B → ℝ) (w : J → ℤ)
    (u : J → I → ℤ) {x : A → ℝ} (h : ∀ j, w j ≠ 0 → eval X (u j) = x) :
    eval (fun z : J × I => times (X z.2) (Y z.1)) (grid w u) = times x (eval Y w) := by
  rw [eval_grid,← right_sum]
  apply eval_eq
  intro j hj
  exact (left_sum X (Y j) (u j)).trans (congrArg (fun b => times b (Y j)) (h j hj))

theorem diff_tensor (X : I → A → ℝ) (Y : J → B → ℝ) (w : J → ℤ)
    (u v : J → I → ℤ) {x : A → ℝ} (h : ∀ j, w j ≠ 0 → eval X (u j) - eval X (v j) = x) :
    eval (fun z : J × I => times (X z.2) (Y z.1)) (grid w u) -
    eval (fun z : J × I => times (X z.2) (Y z.1)) (grid w v) = times x (eval Y w) := by
  rw [← eval_diff,← grid_sub]
  exact grid_tensor X Y w (u-v) (fun j hj => by rw [Pi.sub_apply,eval_diff,h j hj])

#print axioms grid_tensor
#print axioms diff_tensor
end Cyclic.Orders.Joint.Menu
end
