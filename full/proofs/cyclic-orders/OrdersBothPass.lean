import OrdersBothChoice

/-! Collect the hypotheses used in both transverse
directions. An arbitrary further restriction of the
domain preserves every support and discrepancy property. -/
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

structure Pass (D₀ : Point (ZMod p) → Prop) (S : Axes) (i : Fin 3)
    (n₀ s₀ h : ℕ) (B₀ : Slopes p d (Space U.B W)) : Prop where
  fresh : i ∉ S
  include_in : ∀ z, D₀ z → M.S z
  separate : Separate3 D₀ F
  good : ∀ j, Good X' m' D₀ j
  prior : ∀ b ∈ S, Inside (step U.B W) s₀ D₀ (subtracting F₀ B₀ b)
  variation : ConstantOn U W (step U.B W) h i F₀.basis.coarse
    (state U W n₀ (insert i S) B₀) D₀

variable {U W}

theorem Pass.restrict (hh : Pass U W D₀ S i n₀ s₀ h B₀)
    {D₁ : Point (ZMod p) → Prop} (hs : ∀ z, D₁ z → D₀ z) :
    Pass U W D₁ S i n₀ s₀ h B₀ where
  fresh := hh.fresh
  include_in _ hx := hh.include_in _ (hs _ hx)
  separate := hh.separate.restrict hs
  good j := (hh.good j).restrict hs
  prior b hb j a c q hq := hh.prior b hb j a c q
    (Alternating.weaken hq (fun _ h => hs _ h))
  variation _ _ hx hy := hh.variation _ _ (hs _ hx) (hs _ hy)

#print axioms Pass.restrict
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
