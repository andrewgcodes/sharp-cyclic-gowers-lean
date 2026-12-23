import OrdersFoldBlocks

/-! A single character model on the whole packet. Each
letter, whether an actual activated letter or a formal kernel
letter, satisfies the same exact identity. -/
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

def Modeled (F₀ : Fresh M X' m' K' C') (a R₀ : ℕ) (P₀ : Packet M (g'+e) k) :=
  Nonempty (Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)

lemma same_image {U V : Type} (D : DecidableEq V) (f : U → V) (s : Finset U) :
    @Finset.image U V D f s =
      @Finset.image U V (fun x y => Classical.propDecidable (x=y)) f s := by
  exact congrArg (fun d => @Finset.image U V d f s)
    (Subsingleton.elim D (fun a b => Classical.propDecidable (a=b)))

set_option maxHeartbeats 2400000 in
theorem model {a j₀ R₀ ℓ : ℕ} {P₀ : Packet M (g'+e) k}
    (h : Bounds F₀ (320*a) j₀ j₀ P₀) (ha : 2 ≤ a)
    (hl : ℓ ≤ a) (hd : Gate.loss ℓ ≤ 8*a)
    (hj : j₀+2 ≤ 2^ℓ) (hR : R₀ ≤ 2^ℓ) (hc : j₀ ≤ a*R₀) (hr : 18*r ≤ 2^a) :
    Modeled (g':=g') F₀ a (2*R₀) P₀ := by
  obtain ⟨S,hS,hi,hg⟩ := h.grid
  have h₁ : 3*((∑ i, dim Q i)*2) ≤ 2^a := by
    have hv := dim_le (Q:=Q)
    omega
  have h₂ : Padded.Grid (Piece.mixed F₀ P₀.letter) S a (320*a) j₀ :=
    ⟨fun w hw => (hS w hw).trans h₁,hi,fun U hU => by
      have hu := hg U hU
      rw [same_image] at hu
      exact hu⟩
  exact Padded.Grid.model (encode d (dim Q)) (encode_inj _ _) h₂
    ha hl hd hj le_rfl le_rfl hR hc h.error

#print axioms model
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
