import OrdersStencilEdge

/-! Use the same coefficients on two rows. Only the
difference of their heights enters the estimate, so that a common
translation of the height vectors is immaterial. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stencil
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

open Cyclic.Orders.NearFour.PairProof (Slot Compatible Usable Realized unaryValue Surface values)
open Formal (Valid)
open Menu (eval cost)
variable {Y : ZMod p → Vec r} {B : AxisFamily n Y} {s : Slot p j} {U : Vec d}
  {F : ZMod p → ZMod p → ℝ}


theorem combine {V : Vec m} {a : Fin r → ℝ} {z : Fin r → ℤ}
    (ha : ∀ i, IBox k V (a i)) (hr : r ≤ n) (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    IBox (2*n+k) V (eval a z) :=
  Wide.grouped ha (Digits.length hr hz)

theorem compare (hn : 1 ≤ n) (hB : Meet.Bounded _ B) {t : Slot p j}
    (hs : Usable B s) (hc : Compatible n e Y U s)
    (ht : Usable B t) (hd : Compatible n e Y U t)
    {V : Vec m} (hh : ∀ i, IBox k V (height B s i - height B t i))
    {x y : ZMod p} (hxy : B.tag x = B.tag y)
    (h₁ : s.own x = s.own y) (h₂ : t.own x = t.own y) :
    IBox (max (e+1) (2*n+k)) (Fin.append U V)
      (B.D • ((s.F x-t.F x)-(s.F y-t.F y))) := by
  obtain ⟨z,hz,_,he⟩ := B.coeff x y hxy
  have h (i) := (hz i).trans (hB i)
  have hu := (difference hn hs hc h₁ h he).sub (difference hn ht hd h₂ h he)
  have hv := combine hh B.size h
  rw [Menu.eval_sub] at hv
  have H := (hu.mono (le_max_left _ (2*n+k))).append (hv.mono (le_max_right (e+1) _))
  convert H using 1
  simp only [smul_sub]
  abel

#print axioms compare
end Cyclic.Orders.Joint.Stencil
end
