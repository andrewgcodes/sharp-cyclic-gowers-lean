import OrdersCapacityRepeatRatio
import OrdersAlignPrepare
import OrdersAlignLegal

/-! A packet carries its own pure-direction witnesses.
The property is preserved under any finite disjoint union. -/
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

variable (M) in
structure Packet (j k : ℕ) where
  I : Type
  fin : Fintype I
  letter : I → Piece M j
  plenty : ∀ i a, (letter a).z i ≠ 0 →
    repeats (fun i a => (letter a).sym.y i) (fun i a => (letter a).full i)
      (fun i a => (letter a).z i) k i ((letter a).z i)

attribute [instance] Packet.fin

namespace Packet
variable {J : Type} [Fintype J]

def Member (P : Packet M g' h) (s : Piece M g') := ∃ i, P.letter i = s

def union (P : J → Packet M g' h) : Packet M g' h where
  I := Σ j, (P j).I
  fin := inferInstance
  letter i := (P i.1).letter i.2
  plenty := by
    rintro i ⟨j,a⟩ he
    obtain ⟨S,hs,u,hw⟩ := (P j).plenty i a he
    refine ⟨S,hs,u,?_⟩
    intro t ht
    obtain ⟨z,hz⟩ := hw t ht
    exact ⟨⟨j,z⟩,hz⟩

lemma mem_union {fam : J → Packet M g' h} (j : J) {s : Piece M g'}
    (hs : (fam j).Member s) : (union fam).Member s := by
  obtain ⟨i,hi⟩ := hs
  exact ⟨⟨j,i⟩,hi⟩

def pair (P P' : Packet M g' h) : Packet M g' h := union (fun b : Bool => if b then P else P')

lemma left {P P' : Packet M g' h} {s : Piece M g'} (hs : P.Member s) :
    (pair P P').Member s :=
  mem_union (fam:=fun b : Bool => if b then P else P') true hs

lemma right {P P' : Packet M g' h} {s : Piece M g'} (hs : P'.Member s) :
    (pair P P').Member s :=
  mem_union (fam:=fun b : Bool => if b then P else P') false hs

end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
