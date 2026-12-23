import OrdersAlignIntegral

/-! A chart for the next three-dimensional domain. The
record also fixes the three integer multipliers and readout
columns once, before forming any collection of letters. -/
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

def orientation : Fin 3 → Fin 6 := ![2,0,1]

theorem orientation_slot (i : Fin 3) : missing (orientation i) = i := by
  fin_cases i <;> rfl

variable (Q) in
def roleList (i : Fin 3) : ListData (fun e : Y.LetterAt i => e.value) H r :=
  entries (A:=fun j => ListData (fun e : Y.LetterAt j => e.value) H r)
    (Q.coefficients 2).list (Q.coefficients 0).list (Q.coefficients 1).list i

def Tables.factor (i : Fin 3) := ![M.row.mult,M.col.mult,M.last.mult] i

theorem Tables.factor_bounds (i : Fin 3) : 1 ≤ M.factor i ∧ M.factor i ≤ 2^e := by
  fin_cases i
  · exact ⟨M.row.pos,M.row.small⟩
  · exact ⟨M.col.pos,M.col.small⟩
  exact ⟨M.last.pos,M.last.small⟩

variable {m' K' C' : ℕ} {X' : ZMod p → Vec d}

structure Fresh (X' : ZMod p → Vec d) (m' K' C' : ℕ) where
  lifted : Lifts m' X'
  stable : NearFour.StableGrid m' X'
  clock : Clock X'
  all : Entries M X'
  basis : Joint.Chart.Data m' K' C' X'
  large : 2 ≤ C'

namespace Fresh
variable {M} (F₀ : Fresh M X' m' K' C')

theorem move : ∃ i, F₀.basis.χ i = 1 :=
  F₀.clock.hits F₀.basis

theorem old_coarse {x y} (he : F₀.basis.coarse x = F₀.basis.coarse y) :
    T.coarse x = T.coarse y := Entries.coarse M F₀.all F₀.basis F₀.large he

end Fresh
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
