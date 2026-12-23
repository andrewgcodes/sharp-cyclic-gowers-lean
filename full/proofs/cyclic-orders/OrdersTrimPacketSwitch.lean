import OrdersTrimPacketMatrix

/-! Correct the fitted coefficient by the exact change of
the input expression. The multiplier belongs to both terms. -/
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

def delta (n : ℕ) (i : Fin 3) (y : ZMod p × ZMod p) :
    Coeff d →+ Space U.B W :=
  n • (asMap U W).comp ((AddMonoidHom.inr _ _).comp (blockLift M i y d))

theorem raw_split (n : ℕ) {i : Fin 3} {S : Axes} (hi : i ∉ S)
    (x : Point (ZMod p)) :
    raw U W n S x = raw U W n (insert i S) x +
      delta U W n i (companion i x) (F₀.basis.fine (entry i x)) := by
  let y := blockLift M i (companion i x) d (F₀.basis.fine (entry i x))
  have he : (F x,inputAt F₀ S x) = (F x,inputAt F₀ (insert i S) x) + (0,y) :=
    Prod.ext (add_zero _).symm (split_input F₀ hi x)
  change n • asMap U W (F x,inputAt F₀ S x) = _
  erw [he,map_add]
  exact smul_add n (asMap U W (F x,inputAt F₀ (insert i S) x)) (asMap U W (0,y))

variable (B₀ : Slopes p d (Space U.B W))
    (f : ZMod p × ZMod p → Coeff d →+ Space U.B W)

def corrected (n : ℕ) (i : Fin 3) :=
  Function.update B₀ i (fun y => f y - delta U W n i y)

theorem state_switch (n : ℕ) {i : Fin 3} {S : Axes} (hi : i ∉ S)
    (x : Point (ZMod p)) :
    state U W n (insert i S) (corrected U W B₀ f n i) x =
      state U W n S B₀ x - f (companion i x) (F₀.basis.fine (entry i x)) := by
  have he : ∑ j ∈ S, subtracting F₀ (corrected U W B₀ f n i) j x =
      ∑ j ∈ S, subtracting F₀ B₀ j x := by
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by intro h; exact hi (h ▸ hj)
    rw [subtracting,corrected,Function.update_of_ne hji,subtracting]
  rw [state,state,sum_insert hi,he,subtracting,corrected,Function.update_self,
    AddMonoidHom.sub_apply,raw_split U W n hi x]
  abel

#print axioms raw_split
#print axioms state_switch
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
