import OrdersAlignPiece
import OrdersActivationCount

/-! The discrepancy set is the same for every assignment of
mixed entries on this stack. It does not depend on which pure
representatives will later be used for padding. -/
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
open Board.Chosen.Clocks (total)
include F₀

set_option maxHeartbeats 1800000 in
theorem alphabet {G₀ R₀ q : ℕ} (ht : 2 ≤ t) (hG : g ≤ G₀*t^b)
    (hH : H = t^b) (hR : Z.chosen.d ≤ R₀*t^(2*b+2))
    (hd : q ≤ g) (hk : k ≤ g) (ha : A*t^b ≤ g)
    (hT : total J t b ≤ 2^H) (hU : Z.chosen.d ≤ 2^H)
    (hp : 2^e < p) (hr : r ≤ 2^H) (he : e ≤ g') (hg : H+H+g'+1 ≤ A*t^b) :
    ∃ V : Finset ℝ, V.card ≤ 2^(constant J K G₀ R₀*t^(3*b+2)) ∧
      ∀ {I : Type} [Fintype I] (s : I → Piece M g') (w : I → ℤ), cost w ≤ 2^q →
        eval (Piece.mixed F₀ s) w = 0 → eval (fun i => (s i).sym.out) w ∈ V := by
  obtain ⟨V,hV,hh⟩ := Y.count_all ht hG hH hR hd hk ha hT hU
  refine ⟨V,hV,?_⟩
  intro I _ s w hw hzero
  exact hh (fun j => (s j).sym) (Piece.present F₀ s hp hr he hg) w hw hzero

#print axioms alphabet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
