import OrdersMarkLift

/-! A common-neighbour estimate in the form required by
the metric sampling lemma on a single plane. -/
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
variable {D₀ : Point (ZMod p) → Prop} {B₀ : Slopes p d (Space U.B W)}

include H₀ in
theorem comparison (hc : Complete F₀ g' P₀) (n₀ : ℕ)
    (hi : i ∉ S) (hg : 3 ≤ g') (hD : ∀ z, D₀ z → M.S z)
    (hf : Separate3 D₀ F) (hz : Refine.Good X' m' D₀ j) (hR : 0 ≤ R)
    (hb : ∀ b ∈ S, ∀ t q, Quad (D₀ ∘ X₀ t) q →
      Close (step U.B W) R (along (subtracting F₀ B₀ b) X₀ q t))
    (hv : ConstantOn U W (step U.B W) h i F₀.basis.coarse
      (state U W n₀ (insert i S) B₀) D₀)
    {m₀ : ℕ} (hn : n₀*2^(24*a+6)+3*(R+R)+((2^h+2^h)+(2^h+2^h)) ≤ 2^(m₀+4)) :
    Joint.Scale.transverse (step U.B W) m₀ (fun z => D₀ (X₀ z.2 z.1)) F₀.basis
      (fun t => B₀ i (companion i (X₀ 0 t))) := by
  intro q s t hs ht he
  have h₁ : Quad (D₀ ∘ X₀ s) q := hs
  have h₂ : Quad (D₀ ∘ X₀ t) q := ht
  have hh := new_bound H₀ U W hc n₀ hi hg hD h₁ h₂
    (Refine.on_panel H₀ hf h₁) (Refine.on_panel H₀ hf h₂)
    (Refine.visible H₀ hz h₁) he hR (fun b h₀ x => hb b h₀ x q) hv
  rw [map_sub] at hh
  exact hh.mono hn

#print axioms comparison
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
