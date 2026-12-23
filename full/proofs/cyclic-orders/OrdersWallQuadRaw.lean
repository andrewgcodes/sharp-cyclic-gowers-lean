import OrdersWallQuadWitness

/-! Project the formal symbol only after taking both
alternating sums. Its representative cost is the packet
radius times the one global multiplier. -/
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

def scaledRead (n : ℕ) : ℝ × Float d (dim Q) →+ Space U.B W :=
  n • asMap U W

lemma alt_raw (n : ℕ) (f : ZMod p → Point (ZMod p)) (q : Point (ZMod p)) :
    alt4 (raw U W n S ∘ f) q =
      scaledRead U W n (alt4 (F ∘ f) q,alt4 (inputAt F₀ S ∘ f) q) := by
  have he : raw U W n S ∘ f = (scaledRead U W n) ∘ (fun x => (F (f x),inputAt F₀ S (f x))) :=
    rfl
  rw [he,alt_map]
  rfl

include H₀ in
set_option maxHeartbeats 2600000 in
theorem raw_bound (hc : Complete F₀ g' P₀) (n : ℕ)
    (hi : i ∈ S) (hg : 3 ≤ g')
    (hx : Quad (fun y => M.S (X₀ x₀ y)) q)
    (hy : Quad (fun y => M.S (X₀ x₁ y)) q)
    (hf : alt4 (F ∘ X₀ x₀) q = 0) (hf' : alt4 (F ∘ X₀ x₁) q = 0)
    (hz : alt4 X' q = 0) (he : F₀.basis.coarse x₀ = F₀.basis.coarse x₁) :
    Close (step U.B W) (n*2^(24*a+6))
      (alt4 (raw U W n S ∘ X₀ x₀) q - alt4 (raw U W n S ∘ X₀ x₁) q) := by
  obtain ⟨u,hu,he'⟩ := formal_difference H₀ hi hg hx hy hz he
  rw [alt_raw,alt_raw,hf,hf',← map_sub,
    show ((0:ℝ),alt4 (inputAt F₀ S ∘ X₀ x₀) q) -
       (0,alt4 (inputAt F₀ S ∘ X₀ x₁) q) =
       (0,cast (symbol F₀ (fun _ => z) u (fun t => decide (t ∉ S)))) from
       Prod.ext (sub_zero _) he']
  exact (kernel U W hc (fun _ => z) u (fun t => decide (t ∉ S)) hu).nsmul n

#print axioms raw_bound
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
