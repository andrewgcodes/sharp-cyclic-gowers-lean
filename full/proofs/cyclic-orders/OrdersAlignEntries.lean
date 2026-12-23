import OrdersAlignThree

/-! A single stack contains the original visible tuple, old
integral coarse positions, and the two lift lists for each
measured table. -/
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

structure Entries {d : ℕ} (X : ZMod p → Vec d) : Prop where
  original : Includes X Q.visible.X
  old : Includes X (Capacity.digits T)
  row_left : Includes X M.row.graph.Z
  row_right : Includes X M.row.graph.Y
  col_left : Includes X M.col.graph.Z
  col_right : Includes X M.col.graph.Y
  last_left : Includes X M.last.graph.Z
  last_right : Includes X M.last.graph.Y

theorem Entries.trans {d' : ℕ} {X : ZMod p → Vec d} {X' : ZMod p → Vec d'}
    (h : Entries M X) (ht : Includes X' X) : Entries M X' :=
  ⟨ht.trans h.original,ht.trans h.old,ht.trans h.row_left,ht.trans h.row_right,
    ht.trans h.col_left,ht.trans h.col_right,ht.trans h.last_left,ht.trans h.last_right⟩

theorem prepare_entries {l : ℕ} (hu : u ≤ l) (hc : C^9 ≤ 2^l) :
    ∃ d, ∃ X : ZMod p → Vec d, Lifts (u+l+6*e) X ∧ Entries M X := by
  obtain ⟨_,Z,hz,hv,ha⟩ := Align.extend Q.visible.lifts (Capacity.digits_lifts T Q.visible.lifts hu hc)
  obtain ⟨_,X₀,h₀,h₀',e₀,e₀'⟩ := Align.rows hz M.row.graph
  obtain ⟨_,X₁,h₁,h₁',e₁,e₁'⟩ := Align.rows h₀ M.col.graph
  obtain ⟨d,X₂,h₂,h₂',e₂,e₂'⟩ := Align.rows h₁ M.last.graph
  refine ⟨d,X₂,h₂.mono (by omega),?_⟩
  have f := h₂'.trans h₁'
  have g := f.trans h₀'
  exact ⟨g.trans hv,g.trans ha,f.trans e₀,f.trans e₀',h₂'.trans e₁,h₂'.trans e₁',e₂,e₂'⟩

theorem Entries.coarse {B₀ d' B' C' : ℕ} {X : ZMod p → Vec d'}
    (h : Entries M X) (A₀ : Joint.Chart.Data B₀ B' C' X)
    (hc : 2 ≤ C') {x y : ZMod p} (he : A₀.coarse x = A₀.coarse y) :
    T.coarse x = T.coarse y := by
  obtain ⟨g,hg⟩ := h.old
  exact Capacity.inherit_tag T A₀ hc g hg he

#print axioms prepare_entries
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
