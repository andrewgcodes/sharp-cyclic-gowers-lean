import OrdersPackComplete
import OrdersPackBound

/-! The same packet works for all recurrent comparisons and
all formal letters. Both the zero-input discrepancy and the
relative growth estimates are uniform over short signed sums. -/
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
open Board.Chosen.Clocks (total)
open Capacity (price columnCost)

namespace Packet

structure Bounds (q L j : ℕ) (P₀ : Packet M (g'+e) k) : Prop where
  all : Complete F₀ g' P₀
  error : ∃ V : Finset ℝ, V.card ≤ 2^L ∧ ∀ w : P₀.I → ℤ, cost w ≤ 2^q →
    eval (Piece.mixed F₀ P₀.letter) w = 0 → eval (fun i => (P₀.letter i).sym.out) w ∈ V
  grid : ∃ S : Finset (P₀.I → ℤ), (∀ w ∈ S, cost w ≤ 3*((∑ i, dim Q i)*2)) ∧
    Set.InjOn (eval (Piece.mixed F₀ P₀.letter)) (S : Set (P₀.I → ℤ)) ∧
    ∀ U : Finset (P₀.I → ℤ), (∀ w ∈ U, cost w ≤ 2^q) →
      (U.image (eval (Piece.mixed F₀ P₀.letter))).card ≤ S.card * 2^j

def growth (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (h d m' q a l : ℕ) :=
  (h+Capacity.price (dim Q) a+columnCost d m' (q+a) l)*(∑ i, dim Q i)

set_option maxHeartbeats 1600000 in
theorem joint {G₀ R₀ q l : ℕ} (ht : 2 ≤ t) (hG : g ≤ G₀*t^b)
    (hH : H = t^b) (hR : Z.chosen.d ≤ R₀*t^(2*b+2))
    (hd : q ≤ g) (hk : k ≤ g) (ha : A*t^b ≤ g)
    (hT : total J t b ≤ 2^H) (hU : Z.chosen.d ≤ 2^H)
    (hp : 2^e < p) (hr : r ≤ 2^H) (hg : H+H+(g'+e)+1 ≤ A*t^b)
    (hc : C'^9 ≤ 2^l) :
    ∃ P₀ : Packet M (g'+e) k, Bounds F₀ q (constant J K G₀ R₀*t^(3*b+2))
      (growth Q k d m' q (g'+e) l) P₀ := by
  obtain ⟨P₀,hP⟩ := complete F₀ g'
  obtain ⟨V,hV,hv⟩ := alphabet F₀ ht hG hH hR hd hk ha hT hU hp hr (by omega) hg
  exact ⟨P₀,hP,⟨V,hV,hv P₀.letter⟩,padding F₀ P₀ hc⟩

#print axioms joint
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
