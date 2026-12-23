import OrdersCommonTestWitness

/-! The same scalar comparison identities apply in
every output coordinate. All choices on the two sides of each
comparison are made using joint tags. -/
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



variable {g : I → ZMod p → Vec v} {F : Family n W e g}
   {R : Rows s W g} (D : Bundle F R m K)

variable {D} (M : Witness D J)

theorem compare (T : Coherent.Triple D k C)
    (h : l+J ≤ k) (hb : l+2+J ≤ m)
    (x : Drop.Trio I) (hx : T.E x)
    (i j t : Formal (ZMod p))
    (hi : i.Valid (T.one x.1)) (hj : j.Valid (T.two x.2.1)) (ht : t.Valid (T.three x.2.2))
    (vi : i.Valid M.tag) (vj : j.Valid M.tag) (vt : t.Valid M.tag)
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lt : t.length ≤ 2^l)
    (ej : j.eval M.z = i.eval M.z) (et : t.eval M.z = i.eval M.z) (a : Fin v) :
    IBox n (T.U (Drop.total x)) (M.q • Replicas.pay x i j t (project g a)) := by
  let H := M.at_entry a
  have hh := T.check x hx a (M.q • i) (M.q • j) (M.q • t)
    (hi.nsmul _) (hj.nsmul _) (ht.nsmul _) (H.short li h) (H.short lj h) (H.short lt h)
    (H.matched vj vi lj li ej hb) (H.matched vt vi lt li et hb)
  simpa only [Replicas.pay,Formal.eval_nsmul,smul_add] using hh

theorem zero (h : l+1+J ≤ m) (x : I) (hx : D.T x)
    (i : Formal (ZMod p)) (hi : i.Valid (D.tag x)) (vi : i.Valid M.tag)
    (li : i.length ≤ 2^l) (he : i.eval M.z = 0) (a : Fin v) :
    IBox n D.U (M.q • i.eval (project g a x)) :=
  (M.at_entry a).single li h vi he x hx hi

#print axioms compare
#print axioms zero
end Cyclic.Orders.Joint.CommonTest
end
