import OrdersTrimSlopeOpposite

/-! Scale the family of projected coefficients. The same
operation rescales the pointwise formula, with no loss other
than the number of bits of the multiplier. -/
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

variable {U W} {D₁ : Point (ZMod p) → Prop}

lemma move_pair
    (hh : Chosen (bundle (step U.B W) F₀.basis.weight) m₀ D₀ i
      (Refine.column F₀.basis (B₀ i)))
    (hs : ∀ z, D₁ z → D₀ z) (hq : q₀ ≤ 2^h) (hc : h+m₀ ≤ s₀) :
    Chosen (bundle (step U.B W) F₀.basis.weight) s₀ D₁ i
      (Refine.column F₀.basis ((q₀ • B₀) i)) := by
  rw [show Refine.column F₀.basis ((q₀ • B₀) i) = _ from funext fun x => funext fun y =>
    packed_multiple F₀.basis q₀ B₀ i x y]
  exact hh.move hs hq hc

lemma move_internal (hh : Inside (step U.B W) m₀ D₀ (subtracting F₀ B₀ i))
    (hs : ∀ z, D₁ z → D₀ z) (hq : q₀ ≤ 2^h) (hc : h+m₀ ≤ s₀) :
    Inside (step U.B W) s₀ D₁ (subtracting F₀ (q₀ • B₀) i) := by
  rw [show subtracting F₀ (q₀ • B₀) i = _ from funext (apply_multiple (F₀:=F₀) q₀ B₀ i)]
  exact hh.move hs hq hc

lemma move_laws
    (hh : Laws (step U.B W) m₀ D₀ F₀.basis (fun z => q₀ • state U W n₀ S B₀ z) S)
    (hs : ∀ z, D₁ z → D₀ z) {c : ℕ} (hq : c ≤ 2^h) (hc : h+m₀ ≤ s₀) :
    Laws (step U.B W) s₀ D₁ F₀.basis
      (state U W ((q₀*c)*n₀) S ((q₀*c) • B₀)) S := by
  have he : state U W ((q₀*c)*n₀) S ((q₀*c) • B₀) = (fun z => c • q₀ • state U W n₀ S B₀ z) := by
    funext z
    rw [state_multiple,mul_comm q₀ c,mul_smul]
  rw [he]
  exact fun j => (hh j).multiply hs hq hc

#print axioms move_pair
#print axioms move_laws
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
