import OrdersWallQuadComplement

/-! Separate the three matrix contributions in a transverse
quadruple. A fixed input row factors out of the alternating sum. -/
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

variable {S : Axes}

lemma component (f : ZMod p → Float d (dim Q)) (q : Point (ZMod p)) (v : Fin 3) :
    alt4 f q v = alt4 (fun x => f x v) q := by
  simp only [alt4,Pi.add_apply,Pi.sub_apply]

lemma held (X : ZMod p → Point (ZMod p)) (v : Fin 3)
    (h : ∀ y, location (X y) v = z) :
    alt4 (inputAt F₀ S ∘ X) q v =
      matrix (Capacity.coordinate F₀.basis z (v ∉ S)) (alt4 (fun y => hidden M (X y) v) q) := by
  rw [component]
  have hh : (fun x => (inputAt F₀ S ∘ X) x v) =
      columnMap (Capacity.coordinate F₀.basis z (v ∉ S)) ∘ (fun y => hidden M (X y) v) := by
    funext x
    rw [Function.comp_apply,inputAt,h x]
    rfl
  rw [hh,alt_map]
  rfl

include H₀ in
theorem block_i (hi : i ∈ S) (he : F₀.basis.coarse x₀ = F₀.basis.coarse x₁) :
    alt4 (inputAt F₀ S ∘ X₀ x₀) q i = alt4 (inputAt F₀ S ∘ X₀ x₁) q i := by
  rw [held _ _ (H₀.first x₀),held _ _ (H₀.first x₁)]
  have h : (fun y => hidden M (X₀ x₀ y) i) = (fun y => hidden M (X₀ x₁ y) i) := by
    funext y
    rw [← comp_eval i (X₀ x₀ y),← comp_eval i (X₀ x₁ y),H₀.within_i,H₀.within_i x₁]
  simp only [Capacity.coordinate,hi,not_true_eq_false,if_false,he,h]

include H₀ in
theorem block_j (hz : alt4 X' q = 0) (x : ZMod p) :
    alt4 (inputAt F₀ S ∘ X₀ x) q j = 0 := by
  rw [component]
  have h : (fun y => (inputAt F₀ S ∘ X₀ x) y j) =
      rowMap (hidden M (X₀ x 0) j) ∘ (fun y => Capacity.coordinate F₀.basis y (j ∉ S)) := by
    funext y
    rw [Function.comp_apply,inputAt,H₀.second,← comp_eval j (X₀ x y),H₀.within_j,comp_eval]
    rfl
  rw [h,alt_map,alt_position F₀ hz,map_zero]

#print axioms block_i
#print axioms block_j
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
