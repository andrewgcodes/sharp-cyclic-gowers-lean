import OrdersArrayLiftAxis

/-! Retrieve any admissible coefficient directly from
its sorted position. The zero vector gives the identity
at every sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)
open Nil (axis axis_self)


def component (x : Vec (dim G m)) (a : Fin d) :=
  coordinate G ((pack G m).symm x) a

lemma component_eval (x : Vec (dim G m)) (a : Fin d) (z : Sample m) :
    eval z (component G m x a) = value G m x z a :=
  coordinate_value G _ _ _

lemma component_at (x : Vec (dim G m)) (a : Fin (dim G m)) :
    coeff (powers G m a) (component G m x (letter G m a)) = x a :=
  congrFun ((pack G m).apply_symm_apply x) a

lemma lookup (x : Vec (dim G m)) (u : Coeff G.w m 1) :
    coeff u.val.2 (component G m x u.val.1) = x (key G m u) := by
  simpa only [powers,letter,key,Equiv.apply_symm_apply] using
    component_at G m x (key G m u)

theorem value_zero (z : Sample m) : value G m 0 z = 0 := by
  funext a
  change eval z (rebuild G (fun _ => 0) a) = 0
  simp [rebuild]

lemma join_zero (x : Vec (dim G m)) : join G m x 0 = x := by
  apply value_ext G m
  intro z
  rw [value_join,value_zero,G.mul_zero]

lemma zero_join (x : Vec (dim G m)) : join G m 0 x = x := by
  apply value_ext G m
  intro z
  rw [value_join,value_zero,G.zero_mul]

#print axioms component_eval
#print axioms component_at
#print axioms lookup
#print axioms value_zero
#print axioms join_zero
#print axioms zero_join

end Cyclic.Orders.Joint.ArrayLift
end
