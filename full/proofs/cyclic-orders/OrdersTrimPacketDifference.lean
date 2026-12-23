import OrdersTrimPacketState

/-! Changing the peeled set by one axis changes exactly
one matrix block. Its dependence on the fine row is additive. -/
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

open TripleSlope (companion entry)

def fineOnly (v : Coeff d) := Capacity.pack 0 v (0 : Coeff d)

def removeFine (z : Vec l) : Coeff d →+ FloatBlock d l :=
  (rowMap z).comp (AddMonoidHom.mk' fineOnly (by
    intro x y
    funext i
    unfold fineOnly Capacity.pack
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp
    | right i => simp))

theorem matrix_split {l' : ℕ} (x : ZMod p) (z : Vec l') :
    matrix (Capacity.coordinate F₀.basis x True) z =
      matrix (Capacity.coordinate F₀.basis x False) z + removeFine z (F₀.basis.fine x) := by
  have he : Capacity.coordinate F₀.basis x True =
      Capacity.coordinate F₀.basis x False + fineOnly (F₀.basis.fine x) := by
    funext i
    unfold Capacity.coordinate fineOnly Capacity.pack
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp
    | right i => simp
  rw [he]
  exact map_add (rowMap z) _ _

omit [Fact (Nat.Prime p)] in
lemma locate (i : Fin 3) (x : Point (ZMod p)) : location x i = entry i x := by
  fin_cases i <;> rfl

variable (M) in
def complement (i : Fin 3) (y : ZMod p × ZMod p) :=
  hidden M (point i y.1 y.2 0) i

lemma comp_eval (i : Fin 3) (x : Point (ZMod p)) :
    complement M i (companion i x) = hidden M x i := by
  fin_cases i <;> rfl

#print axioms matrix_split
#print axioms comp_eval
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
