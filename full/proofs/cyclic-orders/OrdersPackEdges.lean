import OrdersPackPlane

/-! A family on a retained graph embeds into a packet with
the same rank and every occupied edge. -/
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
namespace Packet
open Joint.Core (Retained)

theorem from_plane {S D₀ : ZMod p → ZMod p → Prop} {i j : Fin 3}
    {f : Edges S → Piece M g'} (hs : Retained D₀ (eps h) S) (hp : Plane S f i j) :
    ∃ P₀ : Packet M g' h, ∀ a, P₀.Member (f a) :=
  ⟨hp.packet hs,fun a => ⟨a,rfl⟩⟩

def point (i : Fin 3) (a b x : ZMod p) : Point (ZMod p) :=
  ![(x,a,b),(a,x,b),(a,b,x)] i

def row (M : Q.Tables e T) (i : Fin 3) (q : Pairs p) (a b : ZMod p) :=
  ∀ t, M.S (point i a b (q.ends t))

def output (f : Point (ZMod p) → ℝ) (i : Fin 3) (q : Pairs p) (a b : ZMod p) :=
  Slots q.ends q.weights (f ∘ point i a b)

def exactEntry (M : Q.Tables e T) (q : Pairs p) (i : Fin 3)
    (a b : ZMod p) (z : Piece M g') :=
  z.sym.out = output F i q a b ∧ z.z i = 0 ∧
    (∀ j, z.full j) ∧
    match i.val with
    | 0 => z.sym.y 1 = a ∧ z.sym.y 2 = b ∧
      (∀ j, (z.z 1 j:ℝ) = Slots q.ends q.weights (fun t => M.col.graph.E t b) j) ∧
      (∀ j, (z.z 2 j:ℝ) = Slots q.ends q.weights (fun t => M.last.graph.E t a) j)
    | 1 => z.sym.y 0 = a ∧ z.sym.y 2 = b ∧
      (∀ j, (z.z 0 j:ℝ) = Slots q.ends q.weights (fun t => M.row.graph.E t b) j) ∧
      (∀ j, (z.z 2 j:ℝ) = Slots q.ends q.weights (M.last.graph.E a) j)
    | _ => z.sym.y 0 = a ∧ z.sym.y 1 = b ∧
      (∀ j, (z.z 0 j:ℝ) = Slots q.ends q.weights (M.row.graph.E b) j) ∧
      (∀ j, (z.z 1 j:ℝ) = Slots q.ends q.weights (M.col.graph.E a) j)

def Realizes (P₀ : Packet M (g'+e) h) (i : Fin 3) (q : Pairs p) :=
  ∃ S, Retained (row M i q) (eps h) S ∧
    ∀ a b, S a b → ∃ z, P₀.Member z ∧ exactEntry M q i a b z

lemma Realizes.mono {P₀ P₁ : Packet M (g'+e) h} {i q}
    (h : Realizes P₀ i q) (hm : ∀ z, P₀.Member z → P₁.Member z) : Realizes P₁ i q := by
  obtain ⟨S,hs,h⟩ := h
  refine ⟨S,hs,?_⟩
  intro a b he
  obtain ⟨z,hz,hz'⟩ := h a b he
  exact ⟨z,hm _ hz,hz'⟩

end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
