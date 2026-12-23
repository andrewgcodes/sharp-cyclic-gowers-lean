import OrdersPackUnion
import OrdersCore

/-! A trimmed word graph supplies all its directions at once.
The attached integers in either block are independent of that
block's missing input. -/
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

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

open Cyclic.Orders.Joint.Activation (ListData)
open Cyclic.Orders.Joint.Catalogue (Lawful Fails)
variable {B s : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
   {π : E →+ G} {R : ℝ}
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (Gap)
variable {r u v C N P : ℕ} {X : ZMod p → Vec d} {L : ℝ}


namespace Plan
variable {Y}
open Cyclic.Orders.Joint.Scale (paired density pairCost pairError AffineAt Budget
    remaining cutoffBits metricBits totalBits errorBits secondCost)
variable {m₁ m₂ l₀ i₀ : ℕ}
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
variable {v' P' N' : ℕ} (Q : Y.Plan u v P N r ((2:ℝ)^l₀))
open Align (Includes Clock)
variable {Q} {e : ℕ} {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T)
open Denom.Exact (ev)
open Joint.Activation (outer)
variable {M} {m' K' C' g' : ℕ} {X' : ZMod p → Vec d}
  (F₀ : Fresh M X' m' K' C')
open Joint.Capacity (repeats)
variable {h : ℕ}
open Joint.Core (Retained)

namespace Packet

abbrev Edges {p : ℕ} (S : ZMod p → ZMod p → Prop) :=
  {z : ZMod p × ZMod p // S z.1 z.2}

lemma fibre_set {S : ZMod p → Prop} (hs : eps h ≤ pr S) :
    ∃ T : Finset (ZMod p), p ≤ 2^h * T.card ∧ ∀ x ∈ T, S x := by
  let T := univ.filter S
  have H : eps h ≤ pr (· ∈ T) := by simpa [T] using hs
  have hh := NearFour.ShortGrid.pr_card H
  rw [ZMod.card] at hh
  exact ⟨T,hh,fun x hx => (mem_filter.mp hx).2⟩

structure Plane (S : ZMod p → ZMod p → Prop) (f : Edges S → Piece M g') (i j : Fin 3) :
    Prop where
  left : ∀ e, (f e).sym.y i = e.val.1
  right : ∀ e, (f e).sym.y j = e.val.2
  full : ∀ e l, (f e).full l
  rest : ∀ e l, l ≠ i → l ≠ j → (f e).z l = 0
  keep_left : ∀ e e', e.val.2 = e'.val.2 → (f e).z i = (f e').z i
  keep_right : ∀ e e', e.val.1 = e'.val.1 → (f e).z j = (f e').z j

namespace Plane
variable {S D₀ : ZMod p → ZMod p → Prop} {i j : Fin 3} {f : Edges S → Piece M g'}
    (P₀ : Plane S f i j)
include P₀

lemma lhs (hs : Retained D₀ (eps h) S) (a : Edges S) :
    repeats (fun i a => (f a).sym.y i) (fun i a => (f a).full i)
      (fun i a => (f a).z i) h i ((f a).z i) := by
  obtain ⟨T,hT,ht⟩ := fibre_set (hs.right _ _ a.property)
  refine ⟨T,hT,fun _ => a.val.2,?_⟩
  intro x hx
  let b : Edges S := ⟨(x,a.val.2),ht _ hx⟩
  refine ⟨b,P₀.left b,P₀.full _ _,P₀.keep_left b a rfl,?_⟩
  intro l hl
  by_cases h' : l=j
  · subst l
    exact .inr ⟨P₀.full _ _,P₀.right b⟩
  exact .inl (P₀.rest b l hl h')

lemma rhs (hs : Retained D₀ (eps h) S) (a : Edges S) :
    repeats (fun i a => (f a).sym.y i) (fun i a => (f a).full i)
      (fun i a => (f a).z i) h j ((f a).z j) := by
  obtain ⟨T,hT,ht⟩ := fibre_set (hs.left _ _ a.property)
  refine ⟨T,hT,fun _ => a.val.1,?_⟩
  intro y hy
  let b : Edges S := ⟨(a.val.1,y),ht _ hy⟩
  refine ⟨b,P₀.right b,P₀.full _ _,P₀.keep_right b a rfl,?_⟩
  intro l hl
  by_cases h' : l=i
  · subst l
    exact .inr ⟨P₀.full _ _,P₀.left b⟩
  exact .inl (P₀.rest b l h' hl)

def packet (hs : Retained D₀ (eps h) S) : Packet M g' h where
  I := Edges S
  fin := inferInstance
  letter := f
  plenty := by
    intro l a ha
    by_cases hl : l=i
    · subst l
      exact P₀.lhs hs a
    by_cases hr : l=j
    · subst l
      exact P₀.rhs hs a
    exact (ha (P₀.rest a l hl hr)).elim

end Plane
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
