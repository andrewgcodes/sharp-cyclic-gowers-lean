import OrdersRelayVector

/-! An ordered pair of vector observations. Only one
choice of horizontal and vertical labels is permitted, even for
many output coordinates. -/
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


structure Family (n : ℕ) (W : Vec d) (e : ℕ) (f : I → H → Vec v) where
  row : ∀ a, Palette n (boxes v e W) (f a)
  P : Idx n → H → Vec v
  reg : ∀ i, Palette n (boxes v e W) (P i)
  id : I → I → Idx n
  label : I → I → H → Idx n
  value : I → I → Idx n → Vec v
  defect : ∀ a b x i, IBox (n+e) W ((f a x + f b x - f (a+b) x -
    P (id a b) x - value a b (label a b x)) i)

structure Rows (n : ℕ) (W : Vec d) (f : I → H → Vec v) where
  S : I → Prop
  mass : eps n ≤ pr S
  q : ℕ
  pos : 1 ≤ q
  bound : q ≤ 2^n
  g : I → Idx n → Vec v
  tag : I → H → Idx n
  P : I → Vec (n*v)
  hit : ∀ a, S a → ∀ x i, Wide.Pair (P a) W n n ((q • f a x - g a (tag a x)) i)


end Cyclic.Orders.Joint.Batch
end
