import OrdersWallMatrix

/-! Fix the three hidden functions and one real matrix
input on the full product. Restrict to the marked domain
only when using the arithmetic estimates. -/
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
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}

def location (x : Point (ZMod p)) : Fin 3 → ZMod p := ![x.1,x.2.1,x.2.2]

variable (M) in
def hidden (x : Point (ZMod p)) : ∀ i, Vec (dim Q i) :=
  entries (A:=fun i => Vec (dim Q i)) (M.row.graph.E x.2.1 x.2.2)
    (M.col.graph.E x.1 x.2.2) (M.last.graph.E x.1 x.2.1)

def input (x : Point (ZMod p)) : Float d (dim Q) :=
  fun i => matrix (Capacity.coordinate F₀.basis (location x i) True) (hidden M x i)

def written (z : Piece M h) : Mixed d (dim Q) :=
  fun i => outer (Capacity.coordinate F₀.basis (z.sym.y i) (z.full i)) (z.z i)

variable {F₀}

lemma full_row (z : Piece M h) (i : Fin 3) (hf : z.full i) :
    cast (written F₀ z) i = (fun j =>
      realZ (outer (Capacity.coordinate F₀.basis (z.sym.y i) True) (z.z i) j)) := by
  change (fun j => realZ (outer (Capacity.coordinate F₀.basis (z.sym.y i) (z.full i))
    (z.z i) j)) = (fun j => realZ (outer (Capacity.coordinate F₀.basis (z.sym.y i)
      True) (z.z i) j))
  rw [show z.full i = True from propext (iff_true_intro hf)]

end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
