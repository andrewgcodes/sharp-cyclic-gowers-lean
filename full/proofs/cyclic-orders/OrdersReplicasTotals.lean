import OrdersReplicasColors

/-! A matching pair of prototype indices cancels at a
fixed total. The same word is used on both triples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


open NearFour.Three (box_add box_sub)
open NearFour.Formal (Valid eval_sub eval_sub_fun eval_add_fun)
variable {a b h : I} {i j : Formal H}

def pay (x : Trio I) (i j k : Formal H) (f : I → H → ℝ) :=
  i.eval (f x.1) + j.eval (f x.2.1) + k.eval (f x.2.2)

def admissible (F : Family n W e f) (x : Trio I) (i : Formal H) :=
  i.Valid (F.label x.1 x.2.1) ∧ i.Valid (F.label (x.1+x.2.1) x.2.2)

def basis (F : Family n W e f) (c : Colour n) (i : Formal H) (t : I) :=
  i.eval (f t) + i.eval (F.P c.1) + i.eval (F.P c.2)

omit [Fintype I] in
lemma expand {x : Trio I} {c : Colour n} (hc : colour F x = c)
    (hi : i.length ≤ 2^l) (hv : admissible F x i) :
    IBox (l+1+(n+e)+1) W (pay x i i i f - basis F c i (total x)) := by
  subst c
  have h₁ := Stack.charge F x.1 x.2.1 i hi hv.1
  have h₂ := Stack.charge F (x.1+x.2.1) x.2.2 i hi hv.2
  dsimp only [pay,basis,colour,total]
  convert box_add h₁ h₂ using 1
  abel

omit [Fintype I] in
lemma subtract {x y : Trio I} {c : Colour n} (hx : colour F x = c) (hy : colour F y = c)
    (ht : total x = total y) (hi : i.length ≤ 2^l)
    (hv : admissible F x i) (hv' : admissible F y i) :
    IBox (l+1+(n+e)+2) W (pay x i i i f - pay y i i i f) := by
  have h := box_sub (expand hx hi hv) (expand hy hi hv')
  rwa [ht,sub_sub_sub_cancel_right] at h

#print axioms expand
#print axioms subtract
end Cyclic.Orders.Joint.Replicas
end
