import OrdersReturnTwoCombine

/-! An arbitrary row index is one fixed translate plus
a difference of retained indices. Each such restoration uses two
old prototypes and two local row labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


theorem restore (Q : Family n W e f) (hp : eps a ≤ pr S)
    (h : Partial k b f S o V) (hx : a+1+n+n ≤ N) (hy : n+n+k+k ≤ N) :
    ∃ g : Row 2 (ZMod p) ℝ, D 2 N g ∧ ∀ x : Fin 2 → ZMod p,
      IBox (max (n+e+1) (b+1)) (Fin.append W V) (f (x 0) (x 1) - g x) := by
  obtain ⟨T,u,hu⟩ := h
  obtain ⟨v,_,_,hv⟩ := Ordered.tag_cover hp
  choose i y z h₁ h₂ he _ using hv
  let X := Idx (a+1) × Idx n × Idx n
  let Y := Idx n × Idx n × Idx k × Idx k
  let j := fun x => (i x,Q.id x (z x),Q.id (v (i x)) (y x))
  let P := fun l : X => term Q (v l.1) l.2.1 l.2.2
  let R := fun x (r : Y) => error Q T x (y x) (z x) (v (i x)) r.1 r.2.1 r.2.2.1 r.2.2.2
  let g := fun x t => (Q.label x (z x) t,Q.label (v (i x)) (y x) t,u (y x) t,u (z x) t)
  have hX : Fintype.card X ≤ 2^N := by
    simp only [X,Idx,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hY : Fintype.card Y ≤ 2^N := by
    simp only [Y,Idx,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨_,tag P R j g hX hY,?_⟩
  intro x
  exact calc_at Q (he (x 0)) (x 1) (hu _ (h₁ _) _) (hu _ (h₂ _) _)

#print axioms restore
end Cyclic.Orders.Joint.ReturnTwo
end
