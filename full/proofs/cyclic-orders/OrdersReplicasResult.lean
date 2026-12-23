import OrdersReplicasKeys

/-! The allowed list after comparing the three words
depends only on the sum of the three row indices. All partitions
are functions of the individual indices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


structure Result (l C : ℕ) where
  E : Trio I → Prop
  pop : eps (700*n) ≤ pr E
  inside : ∀ x, E x → D.S x.1 ∧ D.S x.2.1 ∧ D.S x.2.2
  c : Colour n
  fixed : ∀ x, E x → colour F x = c
  one : I → H → Idx (tagBits n)
  two : I → H → Idx (tagBits n)
  three : I → H → Idx (tagBits n)
  rank : I → ℕ
  size : ∀ t, rank t ≤ C*n^3
  U : ∀ t, Fin (rank t) → ℝ
  check : ∀ x, E x → ∀ i j k : Formal H, i.Valid (one x.1) → j.Valid (two x.2.1) →
    k.Valid (three x.2.2) → i.length ≤ 2^l → j.length ≤ 2^l → k.length ≤ 2^l →
    matchAt D j i → matchAt D k i →
    IBox n (U (total x)) (pay x i j k f)

#print Result
end Cyclic.Orders.Joint.Replicas
end
