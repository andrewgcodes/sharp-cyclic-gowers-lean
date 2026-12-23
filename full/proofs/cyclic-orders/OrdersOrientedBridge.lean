import OrdersOrientedRaw

/-! The same two scalar implications will be used for every
ordering of the axes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)


variable {V : Type} [AddCommGroup V] {d k r l n m : ℕ}

lemma remove_one {x y e f g : V} {P : Fin d → V} (hx : x - e - f = g)
    (hy : IBox n P (y - e)) : IBox n P (x - y - g - f) := by
  rw [← hx,show x-y-(x-e-f)-f = -(y-e) by abel]
  exact Menu.box_neg hy

theorem split_signal {P : Fin k → Fin d → V} {U : Fin m → V} {x y z : V}
    {e f g : Fin k → V}
    (hc : Included P U r l) (hr : n+2 ≤ r)
    (hx : ∀ i, x - e i - f i = g i)
    (hg : ∀ i, IBox n (P i) (g i))
    (hy : ∀ i, IBox n (P i) (y-e i))
    (hz : ∀ i, IBox n (P i) (z-f i)) :
    IBox l U (x-y-z) := by
  exact Menu.split_response (P:=P) (n:=n) (e:=e) (f:=f)
    (fun v hv => hc v (fun i => (hv i).mono hr))
    (fun i => by rw [hx];exact hg i) hy hz

#print axioms remove_one
#print axioms split_signal
end Cyclic.Orders.Joint.Response
end
