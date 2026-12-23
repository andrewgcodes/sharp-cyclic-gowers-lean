import OrdersPackEdges
import OrdersAlignReal2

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

set_option maxHeartbeats 3000000 in
theorem generate012 {q : Pairs p} (hq : Legal F₀ g' q) :
    ∃ P₀ : Packet M (g'+e) k, P₀.Realizes 2 q := by
  obtain ⟨S,hS⟩ := Joint.Core.retain (row M 2 q) (eps_pos k).le
  have H (a : Edges S) : ∃ z : Piece M (g'+e), exactEntry M q 2 a.val.1 a.val.2 z := by
    obtain ⟨z,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq.real012 a.val.1 a.val.2
      (hS.subset _ _ a.property)
      ((hS.right _ _ a.property).trans (Cube.pr_mono
        (fun x hx => hS.subset _ _ hx)))
      ((hS.left _ _ a.property).trans (Cube.pr_mono
        (fun y hy => hS.subset _ _ hy)))
    exact ⟨z,h₀,h₃,h₄,h₁,h₂,h₅,h₆⟩
  choose f hf using H
  have hp : Plane S f 0 1 := by
    refine ⟨fun a => (hf a).2.2.2.1,fun a => (hf a).2.2.2.2.1,fun a => (hf a).2.2.1,?_,?_,?_⟩
    · intro a l hl hl'
      have he : l=2 := by omega
      subst l
      exact (hf a).2.1
    · intro a a' he
      funext l
      apply Int.cast_injective (α:=ℝ)
      rw [(hf a).2.2.2.2.2.1,(hf a').2.2.2.2.2.1,he]
    intro a a' he
    funext l
    apply Int.cast_injective (α:=ℝ)
    rw [(hf a).2.2.2.2.2.2,(hf a').2.2.2.2.2.2,he]
  obtain ⟨P₀,hp₀⟩ := from_plane hS hp
  exact ⟨P₀,S,hS,fun a b h => ⟨_,hp₀ ⟨(a,b),h⟩,hf ⟨(a,b),h⟩⟩⟩

#print axioms generate012
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
