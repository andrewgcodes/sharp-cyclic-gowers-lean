import OrdersBatchPad

/-! One set of rows, one pair of frozen lists, one
tag and one progression are used for all output coordinates.
The statement retains the inclusion in the common multiplier set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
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


variable (F : Family n W e f) (R : Rows s W f)

structure Bundle (l C : ℕ) where
  a : Fin 9 → I
  c : Fin 9 → Idx n
  T : I → Prop
  tag : I → H → Stack.Mark n
  r : ℕ
  U : Vec r
  rank : r ≤ C
  pop : eps (1+n*9) ≤ pr T
  chosen : ∀ x, T x → R.S x
  fixed : ∀ x, T x → key F a x = c
  query : ∀ i, ∀ x, T x → Stack.Holds n l W U (project f i) a
    (fun j => (family F i).P (c j)) x (tag x)

def unpack (D : Bundle F R l k) (i : Fin v) :
    Stack.Data n l W e (project f i) (family F i) k where
  a := D.a
  c := D.c
  S := D.T
  tag := D.tag
  r := D.r
  U := D.U
  rank := D.rank
  pop := D.pop
  fixed := D.fixed
  test := D.query i

def mark (a : Fin 9 → I) (hs : s ≤ Wide.tags n) (x : I) (u : H) : Stack.Mark n :=
  fun j => (F.label x (Stack.others a x j) u,widen hs (R.tag (Stack.others a x j) u))

def divide (q : ℕ) (U : Vec r) : Vec r := fun i => (q:ℝ)⁻¹ * U i

lemma quotient {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (h : IBox n U (q • x)) :
    IBox n (divide q U) x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,Packing.divide_real hq he⟩

#print axioms quotient
end Cyclic.Orders.Joint.Batch
end
