import OrdersMetricReturnRead

/-! All three fitted companion terms and the original
coarse word are read at one triple. The equality in the real
coordinate and every top congruence share a single lifted
error vector. -/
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
open Rate (density errorAt Available)
variable {v₀ m₀ a₀ T₀ c₀ R₀ : ℕ}
  {F₁ : Fresh M X' m' (2^T₀) (2^c₀)} {P₀ : Packet M (g'+e) k}
  {U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a₀ R₀}
  {W : Submodule ℝ (Vec U.d)}

open Refine (Inside Chosen tags)
open Joint.Scale (bundle)
open Joint.Preserve (Fixed Laws)
open TripleSlope (entry companion)
open NearFour.Slope (alt4 Quad)
open MetricWord (Witness bundle_all productMap)
open Drift (project)
open Joint.Scale (evaluate)
open NearFour.Slope (read)
variable {a₁ w₁ k₀ s₀ n₁ : ℕ} {F₂ : Slopes p d (Space U.B W)}
    {D' : Point (ZMod p) → Prop}


def topRadius (r d n w t m : ℕ) (L : ℝ) :=
  (n:ℝ)*2^(m+3)+3*(n*(d*(((((2^t)^2)^10:ℕ):ℝ)*2^w)))+r*L

variable {l' : Fin 3 → ℕ} (R₁ : ∀ i, View F₁ U W D' F₂ i w₁ (l' i))

set_option maxHeartbeats 2700000 in
theorem decode_one {n₂ : ℕ} (hT : 1 ≤ T₀) (hc : 7*T₀ ≤ c₀)
    (hg : Gap U.B W L) (hq : ∀ i, (R₁ i).D ∣ n₁)
    {x : Point (ZMod p)} (hx : D' x) {z : ℝ}
    (h : Close (step U.B W) (2^(m₀+3))
        (n₂ • error U W (F x) (inputAt F₁ univ x) -
          (∑ i, subtracting F₁ F₂ i x) - real U.B W z)) :
    ∃ (w : ∀ i, Vec (l' i)) (v : Vec U.d),
      (∀ i, w i = (R₁ i).gate (companion i x)) ∧ (∀ i, fitsAt (R₁ i) x (w i)) ∧ ‖v‖ ≤ topRadius U.d d n₁ w₁ T₀ m₀ L ∧
      read U.B v = (n₁*n₂) • (U.D • F x) -
        (∑ i, (contractAt (R₁ i) n₁ x (w i)).1) - n₁ • z ∧
      Coord.integral (v - ((n₁*n₂) • readout U (inputAt F₁ univ x) -
        ∑ i, (contractAt (R₁ i) n₁ x (w i)).2)) := by
  choose w hW hw he using fun i => read_one (R₁ i) hT hc (hq i) hx
  obtain ⟨v,hv,hr,hi⟩ := MetricWord.undo (a:=pairValue U (F x) (inputAt F₁ univ x))
    (b:=fun i => subtracting F₁ F₂ i x) (Z:=fun i => contractAt (R₁ i) n₁ x (w i))
    hg h he
  exact ⟨w,v,hW,hw,hv,hr,hi⟩

#print axioms decode_one
end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
