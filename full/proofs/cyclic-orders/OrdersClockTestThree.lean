import OrdersClockTestMatch

/-! Three signed words agreeing on the integer tuple
now have their scaled sum in the common list at the total of
the row indices. Each letter is tested against a unary tag. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



open Spread (Cycle)
variable {I : Type} [Fintype I] [AddCommGroup I]
    {g : I → ZMod m → ℝ} {F : Stack.Family n W e g} {K : ℕ}
    (D : Stack.Data n b W e g F K)

variable {D} (M : Witness D N)

theorem Witness.three {C : ℕ} (T : Replicas.Result D l C)
    (h : k+N ≤ l) (hb : k+2+N ≤ b)
    (x : Drop.Trio I) (hx : T.E x)
    (i j t : Formal (ZMod m))
    (hi : i.Valid (T.one x.1)) (hj : j.Valid (T.two x.2.1)) (ht : t.Valid (T.three x.2.2))
    (vi : i.Valid M.tag) (vj : j.Valid M.tag) (vt : t.Valid M.tag)
    (li : i.length ≤ 2^k) (lj : j.length ≤ 2^k) (lt : t.length ≤ 2^k)
    (ej : j.eval M.z = i.eval M.z) (et : t.eval M.z = i.eval M.z) :
    IBox n (T.U (Drop.total x)) (M.q • Replicas.pay x i j t g) := by
  have hh := T.check x hx (M.q • i) (M.q • j) (M.q • t)
    (hi.nsmul _) (hj.nsmul _) (ht.nsmul _) (M.short li h) (M.short lj h) (M.short lt h)
    (M.matched vj vi lj li ej hb) (M.matched vt vi lt li et hb)
  simpa only [Replicas.pay,Formal.eval_nsmul,smul_add] using hh

#print axioms Witness.three
end Cyclic.Orders.Joint.Digits
end
