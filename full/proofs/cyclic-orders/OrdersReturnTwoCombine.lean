import OrdersReturnTwoTags

/-! Subtract two genuine defects at equal sums and
two differences to the same reference. This cancels the reference
without adding any of its values to the integer list. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


variable {x y z v : ZMod p} {Q : Family n W e f}
  {T : ZMod p → Idx k → ℝ} {u : ZMod p → ZMod p → Idx k}

def term (Q : Family n W e f) (v : ZMod p) (i j : Idx n) (a : ZMod p) :=
  f v a + Q.P i a - Q.P j a

def error (Q : Family n W e f) (T : ZMod p → Idx k → ℝ) (x y z v : ZMod p) (i j : Idx n) (a b : Idx k) :=
  Q.value x z i - Q.value v y j + (T y a - T z b)

omit [NeZero p] in
lemma calc_at (Q : Family n W e f) (he : x+z=v+y)
    (t : ZMod p)
    (hy : IBox b V (f y t - f o t - T y (u y t)))
    (hz : IBox b V (f z t - f o t - T z (u z t))) :
    IBox (max (n+e+1) (b+1)) (Fin.append W V)
      (f x t - (term Q v (Q.id x z) (Q.id v y) t +
        error Q T x y z v (Q.label x z t) (Q.label v y t) (u y t) (u z t))) := by
  have h₁ := Q.defect x z t
  rw [he] at h₁
  have h₂ := h₁.sub (Q.defect v y t)
  have h₃ := (h₂.mono (le_max_left _ (b+1))).append ((hy.sub hz).mono
    (le_max_right (n+e+1) _))
  unfold term error
  convert h₃ using 1
  abel

#print axioms calc_at
end Cyclic.Orders.Joint.ReturnTwo
end
