import OrdersTetCancel

/-! The complementary domain inherits the separate
Freiman equations from the actual task. All restrictions
are made on the original triple support. -/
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
open Joint.Response.Alternating (Killed zero_included)
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)

variable (M) in
def faces (i : Fin 3) (z : ZMod p × ZMod p) := ∃ b, M.S (point i z.1 z.2 b)

theorem aux (i : Fin 3) {z : ZMod p × ZMod p} (hz : faces M i z) :
    sndDom (Z.chosen.D ∘ (Y.clocks.tasks (orientation i)).order) z := by
  obtain ⟨b₀,hb₀⟩ := hz
  have h := Y.sub _ (M.sub _ hb₀).1.1.1
  refine ⟨b₀,?_⟩
  fin_cases i <;> exact h

theorem separate (i : Fin 3) :
    Separate (faces M i) (Y.clocks.tasks (orientation i)).q := by
  obtain ⟨h₁,h₂⟩ := (Y.clocks.tasks (orientation i)).separate
  constructor
  · intro a x y z t hx hy hz ht
    exact h₁ a x y z t (aux i hx) (aux i hy) (aux i hz) (aux i ht)
  intro a x y z t hx hy hz ht
  exact h₂ a x y z t (aux i hx) (aux i hy) (aux i hz) (aux i ht)

lemma row_mem {y z : ZMod p} (h : faces M 0 (y,z)) : M.row.E (y,z) := by
  obtain ⟨x,hx⟩ := h
  exact (M.support x y z hx).1

lemma col_mem {x z : ZMod p} (h : faces M 1 (x,z)) : M.col.E (x,z) := by
  obtain ⟨y,hy⟩ := h
  exact (M.support x y z hy).2.1

lemma last_mem {x y : ZMod p} (h : faces M 2 (x,y)) : M.last.E (x,y) := by
  obtain ⟨z,hz⟩ := h
  exact (M.support x y z hz).2.2

#print axioms separate
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
