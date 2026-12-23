import OrdersStencilCompare

/-! A vector discrepancy uses the same scalar list at
all positions. The coefficients may be chosen separately at each
position. -/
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


open NearFour.Exact.Spectral (boxBalls)

def boxes (r e : ℕ) (U : Vec d) : Balls (Vec r) where
  near t x := ∀ i, (boxBalls e U).near t (x i)
  zero t _ := (boxBalls e U).zero t
  inv hx i := (boxBalls e U).inv (hx i)
  mono ht hx i := (boxBalls e U).mono ht (hx i)
  triangle hx hy i := (boxBalls e U).triangle (hx i) (hy i)

def flat (T : Fin m → Vec r) : Vec (Fintype.card (Fin m × Fin r)) :=
  (fun x : Fin m × Fin r => T x.1 x.2) ∘ (Fintype.equivFin _).symm

theorem flatten {T : Fin m → Vec r} {v : Vec r} (h : IBox k T v) (i : Fin r) :
    IBox k (flat T) (v i) := by
  obtain ⟨z,hz,rfl⟩ := h
  let c := fun x : Fin m × Fin r => if x.2 = i then z x.1 else 0
  have hc (x : Fin m × Fin r) : (c x).natAbs ≤ 2^k := by
    unfold c
    split
    · exact hz _
    simp
  have he := Menu.layout (fun x : Fin m × Fin r => T x.1 x.2) c hc
  simpa only [Fintype.sum_prod_type,c,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true,
    flat,Denom.Exact.ev,Finset.sum_apply,Pi.smul_apply] using he

#print axioms flatten
end Cyclic.Orders.Joint.Stencil
end
