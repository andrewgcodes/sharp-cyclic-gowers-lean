import OrdersCoherentSecond

/-! Read every coordinate of a vector observation through
the same integer array and multiplier. Only the single scalar error
list appears in the conclusions for signed words. -/
noncomputable section
namespace Cyclic.Orders.Joint.CommonTest
open Finset
open NearFour (Vec Formal)
open Cube (pr)
open Ordered (Idx)
open Sharp (eps)
open Denom.Exact (IBox)
open Menu (eval)
open Digits (Measured)
open Cyclic.Orders.Joint.Batch (Family Rows Bundle unpack family project)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n v l d k e b m s K J A B C : ℕ} [NeZero p] {W : Vec d}
    {I : Type} [AddCommGroup I] [Fintype I]



theorem single {g : ZMod p → Vec v} (h : Relay.JointRead n W g) :
    Measured n W (fun i x => g x i) := by
  obtain ⟨q,r,z,P,T,u,hq,hb,hz,hh⟩ := h
  refine ⟨q,r,z,u,hq,hb,hz,?_⟩
  intro w hv he j hj i
  apply Digits.test_one (f:=fun x => g x i) (T:=fun x => T (u x) i)
    (P:=fun a => P a i) _ (hv.mono fun x y h => by rw [h]) hj he
  intro x
  simpa only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,eval,Finset.sum_apply] using hh x i

#print axioms single
end Cyclic.Orders.Joint.CommonTest
end
