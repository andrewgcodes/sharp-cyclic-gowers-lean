import OrdersClockTestPair

/-! The triple event and the list by total are both
fixed before the three words are supplied. Only inclusion of
one additional common tag is required. -/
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



variable {B C J A : ℕ} {F : Ordered.Row 2 (ZMod m) ℝ}
   (R : Pair B C J A n e W F)

theorem Pair.compare (hn : 2 ≤ n) (x : Drop.Trio (ZMod m)) (hx : R.tests.E x)
    (i j k : Formal (ZMod m))
    (hi : i.Valid (R.tests.one x.1)) (hj : j.Valid (R.tests.two x.2.1))
    (hk : k.Valid (R.tests.three x.2.2))
    (vi : i.Valid R.readout.tag) (vj : j.Valid R.readout.tag) (vk : k.Valid R.readout.tag)
    (li : i.length ≤ 2^(A*n)) (lj : j.length ≤ 2^(A*n)) (lk : k.length ≤ 2^(A*n))
    (ej : j.eval R.readout.z = i.eval R.readout.z)
    (ek : k.eval R.readout.z = i.eval R.readout.z) :
    IBox n (R.tests.U (Drop.total x))
      (R.readout.q • Replicas.pay x i j k (Stack.uncurryRow F)) :=
  R.readout.three R.tests (by rw [add_mul]) (by rw [add_mul,add_mul,one_mul];omega)
    x hx i j k hi hj hk vi vj vk li lj lk ej ek

theorem Pair.return_zero (hn : 2 ≤ n) (a : ZMod m) (ha : R.data.S a)
    (i : Formal (ZMod m)) (hi : i.Valid (R.data.tag a)) (vi : i.Valid R.readout.tag)
    (li : i.length ≤ 2^(A*n)) (he : i.eval R.readout.z = 0) :
    IBox n R.data.U (R.readout.q • i.eval (Stack.uncurryRow F a)) :=
  R.readout.single li (by rw [add_mul,add_mul,one_mul];omega) vi he a ha hi

#print axioms Pair.compare
#print axioms Pair.return_zero
end Cyclic.Orders.Joint.Digits
end
