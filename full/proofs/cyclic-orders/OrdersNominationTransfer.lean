import OrdersNominationWords

/-! Global errors are certified by a single occupied witness at
the given label. The individual measurements may have been
nominated using entirely different supports. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Response (Included)

variable {V J : Type} [AddCommGroup V] [Fintype J] {n k b d l m : ℕ}
  {P : Fin k → Fin d → V} {U : Fin l → V}

theorem split_response {x y z : V} {e f : Fin k → V}
    (h : Included P U (n+2) m)
    (hx : ∀ i, IBox n (P i) (x-e i-f i))
    (hy : ∀ i, IBox n (P i) (y-e i))
    (hz : ∀ i, IBox n (P i) (z-f i)) : IBox m U (x-y-z) := by
  apply h
  intro i
  have hh := ((hx i).sub (hy i)).sub ((hz i).mono (Nat.le_succ n))
  rwa [show x-e i-f i-(y-e i)-(z-f i) = x-y-z by abel] at hh

theorem relation (h : Included P U (b+n) m)
    (w : J → ℤ) (e : J → Fin k → V) (y : J → V)
    (hw : cost w ≤ 2^b) (he : eval e w = 0)
    (hy : ∀ i j, w j ≠ 0 → IBox n (P i) (y j-e j i)) : IBox m U (eval y w) := by
  apply h
  intro i
  have H := box_eval w _ hw (hy i)
  rwa [eval_sub,eval_component,he,Pi.zero_apply,sub_zero] at H

theorem drift (h : Included P U (b+(n+1)+1) m)
    (w : J → ℤ) (y y' x x' : J → V) (e : J → Fin k → V) (g g' : J → Fin k → V)
    (hw : cost w ≤ 2^b)
    (hx : ∀ j, w j ≠ 0 → IBox m U (x j-y j))
    (hx' : ∀ j, w j ≠ 0 → IBox m U (x' j-y' j))
    (hr : ∀ i j, w j ≠ 0 → IBox n (P i) (x j-g j i-e j i))
    (hr' : ∀ i j, w j ≠ 0 → IBox n (P i) (x' j-g' j i-e j i))
    (hg : ∀ i, IBox n (P i) (eval (fun j => g j i-g' j i) w)) :
    IBox (b+(m+1)+1) U (eval (fun j => y j - y' j) w) := by
  let X := fun j => x j-x' j
  have hX : IBox m U (eval X w) := by
    apply h
    intro i
    let G := fun j => g j i - g' j i
    have hh (j) (hj : w j ≠ 0) : IBox (n+1) (P i) (X j - G j) := by
      have H := (hr i j hj).sub (hr' i j hj)
      rwa [show x j-g j i-e j i-(x' j-g' j i-e j i) = X j-G j by unfold X G;abel] at H
    have H := box_add (box_eval w _ hw hh) ((hg i).mono
      (show n ≤ b+(n+1) by omega))
    change IBox _ _ (eval (fun j => X j-G j) w + eval G w) at H
    rwa [eval_sub,sub_add_cancel] at H
  let Y := fun j => y j-y' j
  have he (j) (hj : w j ≠ 0) : IBox (m+1) U (X j-Y j) := by
    have H := (hx j hj).sub (hx' j hj)
    rwa [show x j-y j-(x' j-y' j) = X j-Y j by unfold X Y;abel] at H
  have H := (hX.mono (show m ≤ b+(m+1) by omega)).sub (box_eval w _ hw he)
  rw [eval_sub X Y,sub_sub_cancel] at H
  exact H

#print axioms split_response
#print axioms relation
#print axioms drift
end Cyclic.Orders.Joint.Menu
end
