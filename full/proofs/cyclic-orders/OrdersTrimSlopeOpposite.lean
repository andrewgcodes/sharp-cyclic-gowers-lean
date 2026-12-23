import OrdersTrimSlopeAdvance

/-! Preserve all transverse laws after subtracting the
chosen fine slope. The opposite-axis multipliers are applied
to the new state only after both domains are fixed. -/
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

open Joint.Preserve (Laws GoodAt Given)
open TripleSlope (companion entry)
variable {q₀ c₀ w₀ w₁ R₁ : ℕ}

variable {U W} {f : ZMod p × ZMod p → Coeff d →+ Space U.B W}
  {b : ZMod p × ZMod p → Coeff d → Space U.B W}

def otherMass (v n w w' : ℕ) := Preserve.loss (Preserve.loss v w n) w' n
def otherDen (w w' : ℕ) := Preserve.den w + Preserve.den w'

set_option maxHeartbeats 4600000 in
theorem maintain
    (hi : i ∉ S) (hz : Good X' m' D₀ i)
    (hL : Laws (step U.B W) m₀ D₀ F₀.basis (state U W n₀ S B₀) S)
    (hf : Given (step U.B W) m₀ D₀ F₀.basis (state U W n₀ S B₀) i f b)
    (hp : eps v₀ ≤ pr D₀) (hl : Gap U.B W L)
    (hC : (Joint.Chart.Data.laterBase w₀)^7 ≤ C') (hw : 2*(v₀+1+4*m')+3 ≤ w₀)
    (hC' : (Joint.Chart.Data.laterBase w₁)^7 ≤ C')
    (hw' : 2*(Preserve.loss v₀ w₀ m'+1+4*m')+3 ≤ w₁)
    (hs : 2^(2000000*w₀+m₀+100) ≤ L) (hs' : 2^(2000000*w₁+m₀+100) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^otherDen w₀ w₁ ∧ ∃ T : Point (ZMod p) → Prop,
      (∀ z, T z → D₀ z) ∧ eps (otherMass v₀ m' w₀ w₁) ≤ pr T ∧
      Laws (step U.B W) (Preserve.bound w₀ w₁ v₀ m' m₀) T F₀.basis
        (fun z => q • state U W n₀ (insert i S) (corrected U W B₀ f n₀ i) z) (insert i S) := by
  obtain ⟨hπ⟩ := Rectify.from_gap hl
  have ht := Preserve.together (Refine.front p i) (Refine.back p i)
    F₀.lifted F₀.stable hi hC hw hC' hw' hf hL hp hz Drift.roots hπ hs hs'
  have he : state U W n₀ (insert i S) (corrected U W B₀ f n₀ i) =
      Preserve.removeSlope F₀.basis (state U W n₀ S B₀) i f :=
    funext (state_switch U W B₀ f n₀ hi)
  rw [he]
  exact ht

#print axioms maintain
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
