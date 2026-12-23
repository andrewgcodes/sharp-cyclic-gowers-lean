import OrdersChoiceScale
import OrdersOrientedAll

/-! Keep the data and the same common box so the three laws can
be applied together, without reconstructing an independent
response at each use. -/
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

variable {p : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]

structure Return (H m n l w g x d : ℕ) (D : Point (ZMod p) → Prop)
    (F : Point (ZMod p) → V) where
  u : ℕ
  h : ℕ
  board : Board p V u h
  rate : ℕ
  chosen : board.Chosen rate H
  common : chosen.d ≤ d
  input : board.F = F
  inside : ∀ z, board.E z → D z
  ordinary : board.n = n
  hidden : board.m = m
  reference : board.l = l
  words : board.b = w
  relations : board.length = g
  copies : board.count = x
  limit : board.length+(board.bits+1)+1 ≤ rate

namespace Return
variable {H m n l w g x d : ℕ} {D : Point (ZMod p) → Prop}
    {F : Point (ZMod p) → V} (R : Return H m n l w g x d D F)

theorem subset (z) (hz : R.chosen.D z) : D z :=
  R.inside z (R.board.live (R.chosen.sub z hz))

theorem density :
    eps (l+3*(2*(n+n+l+1)+4)+1) ≤ pr R.chosen.D := by
  simpa only [R.reference,R.ordinary] using R.chosen.density

theorem common_relations (i : Fin 3) (c : ZMod p)
    (hc : ∃ z, R.chosen.D z ∧ Board.label i z = c)
    {J : Type} [Fintype J] (v : J → ℤ) (e : J → Fin R.board.count → V)
    (hv : cost v ≤ 2^g)
    (he : ∀ j, v j ≠ 0 → R.board.eligible i c (e j)) (h : eval e v = 0) :
    IBox H R.chosen.U (eval (R.chosen.C i c ∘ e) v) := by
  refine R.chosen.relation i c hc v e ?_ hv he h
  have hh := R.limit
  rw [R.relations] at hh
  omega

theorem rank (a : ZMod p) :
    Fintype.card (R.board.Idx012 a) ≤ x*(n+1) ∧
    Fintype.card (R.board.Idx021 a) ≤ x*(n+1) ∧
    Fintype.card (R.board.Idx102 a) ≤ x*(n+1) ∧
    Fintype.card (R.board.Idx120 a) ≤ x*(n+1) ∧
    Fintype.card (R.board.Idx201 a) ≤ x*(n+1) ∧
    Fintype.card (R.board.Idx210 a) ≤ x*(n+1) := by
  simpa only [R.copies,R.ordinary] using R.board.ranks a

#print axioms subset
#print axioms density
#print axioms common_relations
#print axioms rank
end Return
end Cyclic.Orders.Joint.Response
end
