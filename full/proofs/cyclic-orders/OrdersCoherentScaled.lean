import OrdersBatchFirst

/-! All coordinates use the same selected denominator.
Charge the three private contributions jointly to their common
scalar lists, keeping the previous errors in one block. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coherent
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}
open Cyclic.Orders.Joint.Batch (Rows Family Bundle project family unpack)
open Cyclic.Orders.Joint.Replicas (pay matchAt three)
open Drop (Trio total move)
variable {K : ℕ} {F : Family n W e f} {R : Rows s W f} (D : Bundle F R m K)


omit [AddCommGroup H] in
theorem scaled {x : Trio I} (hx : R.S x.1 ∧ R.S x.2.1 ∧ R.S x.2.2)
    (a : Fin v) {i j k : Formal H}
    (hi : i.Valid (R.tag x.1)) (hj : j.Valid (R.tag x.2.1)) (hk : k.Valid (R.tag x.2.2))
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k.length ≤ 2^l) :
    Wide.Pair (three R.P x) W (l+1+s) (l+1+s+2) (R.q • pay x i j k (project f a)) := by
  have hh := Batch.private_word R hx.2.2 hk lk a
  obtain ⟨u,w,h₁,h₂,he⟩ := hh
  rw [pay,smul_add,smul_add]
  exact Replicas.plus (Replicas.plus (Batch.private_word R hx.1 hi li a)
    (Batch.private_word R hx.2.1 hj lj a)) ⟨u,w,h₁,h₂.mono (Nat.le_succ _),he⟩

#print axioms scaled
end Cyclic.Orders.Joint.Coherent
end
