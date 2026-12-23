import OrdersTripleSlopeFifth

/-! The partially subtracted expression has one actual
input matrix, with fine rows omitted exactly at peeled axes.
The identity is pointwise before imposing any line estimates. -/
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
variable {F₀} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open TripleSlope (companion entry)
abbrev Axes := Finset (Fin 3)
abbrev Slopes (p d : ℕ) (G : Type) [AddCommGroup G] :=
  Fin 3 → ZMod p × ZMod p → Coeff d →+ G

variable (F₀) in
def inputAt (S : Axes) (x : Point (ZMod p)) : Float d (dim Q) :=
  fun i => matrix (Capacity.coordinate F₀.basis (location x i) (i ∉ S)) (hidden M x i)

def raw (n : ℕ) (S : Axes) (x : Point (ZMod p)) :=
  n • error U W (F x) (inputAt F₀ S x)

variable (F₀) in
def subtracting {G₀ : Type} [AddCommGroup G₀] (B : Slopes p d G₀)
    (i : Fin 3) (x : Point (ZMod p)) :=
  B i (companion i x) (F₀.basis.fine (entry i x))

def state (n : ℕ) (S : Axes) (B : Slopes p d (Space U.B W)) (x : Point (ZMod p)) :=
  raw U W n S x - ∑ i ∈ S, subtracting F₀ B i x

theorem initial (n : ℕ) (B : Slopes p d (Space U.B W)) (x : Point (ZMod p)) :
    state U W n ∅ B x = n • residual U W x := by
  have hx : inputAt F₀ ∅ x = input F₀ x := by
    funext i
    simp only [inputAt,input,notMem_empty,not_false_eq_true]
  rw [state,raw,sum_empty,sub_zero,hx]
  rfl

#print axioms initial
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
