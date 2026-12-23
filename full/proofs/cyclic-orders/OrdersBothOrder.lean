import OrdersBothBudget

/-! Fit one order of the two companion entries. The
order changes only the permutation of the initial triples. -/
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
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open Joint.Response.Alternating (Killed)
open TripleSlope (entry companion)

variable {i j l : Fin 3}

variable {F₀} {z x₀ x₁ : ZMod p} {q : Point (ZMod p)}
   {X₀ : ZMod p → ZMod p → Point (ZMod p)}
   (H₀ : Panel i j l z X₀)
variable {S : Axes} {a R₀ : ℕ} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open Contrast (along)
open Joint.Scale (AffineAt bundle)
open Refine (Good Frame)
variable {D₀ : Point (ZMod p) → Prop} {B₀ : Slopes p d (Space U.B W)}

open Refine (Inside Chosen Obtain)
variable {s₀ n₀ b₀ v₀ m₀ : ℕ}

variable {U W}

set_option maxHeartbeats 3000000 in
theorem Pass.obtain_order (hh : Pass U W D₀ S i n₀ s₀ h B₀)
    (A₀ : Frame p i j l) (hc : Complete F₀ g' P₀) (hg : 3 ≤ g')
    (hm : FitsCost n₀ a s₀ h m₀)
    (hp : eps v₀ ≤ pr D₀) (hl : Gap U.B W L)
    (hy : Permit p d U.d m' K' C' v₀ b₀ m₀ L) :
    Obtain A₀ (bundle (step U.B W) F₀.basis.weight) D₀
      (Refine.column F₀.basis (B₀ i)) (charge₁ v₀ b₀) (mass₁ v₀ b₀) (error₁ v₀ b₀ m₀) :=
  corrected_fit U W A₀ hc n₀ hh.fresh hg hh.include_in hh.separate hh.good
    (by positivity : (0:ℝ) ≤ 2^s₀) (fun z b hb => (hh.prior b hb).along (A₀.panel z))
    hh.variation hm hy.two hy.level hy.blocks hy.scale hy.width hp hl hy.gap hy.affine hy.target

def charge₂ (v b c : ℕ) := charge₁ v b + charge₁ (mass₁ v b) c
def mass₂ (v b c : ℕ) := mass₁ (mass₁ v b) c
def error₂ (v b c m : ℕ) :=
  max (charge₁ (mass₁ v b) c + error₁ v b m) (charge₁ v b + error₁ (mass₁ v b) c m)

#print axioms Pass.obtain_order
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
