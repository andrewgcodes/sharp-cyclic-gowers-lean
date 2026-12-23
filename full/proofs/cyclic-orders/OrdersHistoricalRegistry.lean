import OrdersHistoricalColor

/-! Bundle the three measured charts with their three ordinary
lists. Each list retains the two original projections and both
reference sections. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {p n k m l : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

structure Measured (n m : ℕ) (A : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V) where
  r : ℕ
  s : ℕ
  d : ℕ
  plane : Menu.Plane p r s d n A q
  width : d ≤ m
  separate : Separate A plane.hidden

theorem measure_chart {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
    (h : ∃ j ≤ n, ∃ u ≤ m, Chart j u A q) :
    Nonempty (Measured n m A q) := by
  obtain ⟨j,hj,u,hu,h⟩ := h
  obtain ⟨r,s,d,hd,M,hM⟩ := Menu.Plane.measured h
  let N : Menu.Plane p r s d n A q :=
    ⟨M.Z,M.Y,M.U,M.P,M.Q,M.E,M.hz.mono hj,M.hy.mono hj,
      fun a b h => (M.bounded a b h).mono hj,M.residue,M.value⟩
  exact ⟨⟨r,s,d,N,hd.trans hu,hM⟩⟩

structure ReferenceData [NeZero p] (n m l : ℕ) (D : Point (ZMod p) → Prop)
    (R S T : ZMod p → ZMod p → V) where
  row : Measured n m (fstDom D) R
  col : Measured n m (sndDom D) S
  last : Measured n m (trdDom D) T
  a : ZMod p
  b : ZMod p
  c : ZMod p
  domain : Point (ZMod p) → Prop
  cross : ∀ z, domain z → Cross (fun y => D y ∧ DenseAt (n+3) D y) a b c z
  first : Axis p col.r last.r (n+n+l+1) (axisDom (Equiv.refl _) domain)
    col.plane.Z last.plane.Z (fun x => S x c) (fun x => T x b)
  second : Axis p row.r last.s (n+n+l+1) (axisDom (rot _).symm domain)
    row.plane.Z last.plane.Y (fun y => R y c) (T a)
  third : Axis p row.s col.s (n+n+l+1) (axisDom (rot _) domain)
    row.plane.Y col.plane.Y (R b) (S a)
  live : Point (ZMod p) → Prop
  subset : ∀ z, live z → domain z
  first_ok : Freiman (axisDom (Equiv.refl _) live) first.X
  second_ok : Freiman (axisDom (rot _).symm live) second.X
  third_ok : Freiman (axisDom (rot _) live) third.X
  density : eps (l+3*(2*(n+n+l+1)+4)) ≤ pr live

#print axioms measure_chart
end Cyclic.Orders.Joint.Response
end
