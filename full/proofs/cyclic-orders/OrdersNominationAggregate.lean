import OrdersNominationField

/-! Collect the line differences into a single signed word on
the plane before using the integral tensor menu. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I J H V : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
  [AddCommGroup V] {n k : ℕ}

def aggregate (w : J → ℤ) (u : J → I → ℤ) (b b' : J → H) :=
  grid w (fun j => grid (u j) (fun _ => step (b j) (b' j)))

def locations (x : J → I → H) (z : J × I × H) := (z.2.2,x z.1 z.2.1)

lemma aggregate_cost {w : J → ℤ} {u : J → I → ℤ} (b b' : J → H)
    (hw : cost w ≤ 2^k) (hu : ∀ j, cost (u j) ≤ 2^n) :
    cost (aggregate w u b b') ≤ 2^(k+(n+1)) :=
  grid_cost _ _ hw (fun j => grid_cost _ _ (hu j) (fun _ => by simpa using step_cost (b j) (b' j)))

omit [Fintype I] [Fintype J] [Fintype H] in
lemma aggregate_support {w : J → ℤ} {u : J → I → ℤ} {b b' : J → H} {x : J → I → H}
    {A : H × H → Prop}
    (ha : ∀ j, w j ≠ 0 → ∀ i, u j i ≠ 0 → A (b j,x j i) ∧ A (b' j,x j i)) :
    Supported (A ∘ locations x) (aggregate w u b b') := by
  apply grid_domain
  intro j hj
  apply grid_domain
  intro i hi
  exact step_domain (A:=fun y => A (y,x j i)) (ha j hj i hi).1 (ha j hj i hi).2

theorem aggregate_eval (w : J → ℤ) (u : J → I → ℤ) (b b' : J → H) (x : J → I → H)
    (q : H → H → V) :
    eval (Function.uncurry q ∘ locations x) (aggregate w u b b') =
      eval (fun j => eval (q (b j) ∘ x j) (u j) - eval (q (b' j) ∘ x j) (u j)) w := by
  rw [aggregate,eval_grid]
  apply eval_eq
  intro j _
  rw [eval_grid,← eval_sub]
  exact eval_eq _ (fun i _ => eval_step (fun y => q y (x j i)) _ _)

#print axioms aggregate_eval
end Cyclic.Orders.Joint.Menu
end
