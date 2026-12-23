import OrdersReturnLayerSheet

/-! Build the real presentation directly from the
three selected pair witnesses. Both coefficient arrays are
fixed on the plane before choosing the evaluation point. -/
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
variable {l' : Fin 3 → ℕ} {a : ℕ}
  (R₁ : ∀ i, View F₁ U W D' F₂ i w₁ (l' i)) (q n₂ : ℕ)
  (V : Fin a → ℝ) (z : Point (Coeff d) → Fin a → ℤ)


def layerRow (i : Fin 3) : SlopeRow p d (l' i) U.d where
  lower := new_pair (R₁ i)
  A := shortRead F₁.basis
  P := MetricWord.main (R₁ i).P (R₁ i).W
  W := (R₁ i).W
  factor := q / (R₁ i).D

def layerSheet : Sheet p where
  d := d
  X := X'
  coarse := F₁.basis.coarse
  C := longRead F₁.basis
  oldWidth := dim Q
  old := originals M
  q := U.d
  oldMap := (q*n₂) • readout U
  newWidth := l'
  slope := layerRow R₁ q
  a := a
  V := q • V
  z := z
  D := q*n₂*U.D
  B := U.B

lemma layer_response (x : Point (ZMod p)) :
    (layerSheet R₁ q n₂ V z).response x =
      ∑ i, contractAt (R₁ i) q x ((R₁ i).gate (companion i x)) := by
  apply sum_congr rfl
  intro i _
  rw [SlopeRow.parts]
  change (q / (R₁ i).D) • contractLin (shortRead F₁.basis) (X' (entry i x))
    (readAt (R₁ i) x ((R₁ i).gate (companion i x))) = _
  rw [read_fine]
  rfl

lemma layer_initial (x : Point (ZMod p)) :
    (layerSheet R₁ q n₂ V z).initial x =
      (q*n₂) • readout U (inputAt F₁ univ x) := by
  change (q*n₂) • readout U (fun i j => coarseRow F₁.basis (X' (entry i x)) j •
    (originals M i).H (companion i x)) = _
  apply congrArg (fun y => (q*n₂) • readout U y)
  funext i j
  have he : location x i = entry i x := by fin_cases i <;> rfl
  simp only [inputAt,matrix,he,mem_univ,not_true_eq_false,originals_apply,extend_coarse]

lemma layer_word (x : Point (ZMod p)) :
    ev (layerSheet R₁ q n₂ V z).V ((layerSheet R₁ q n₂ V z).word x) =
      q • ev V (z (tags F₁.basis.coarse x)) := by
  change ev (q • V) (z (tags F₁.basis.coarse x)) = _
  rw [ev,ev,smul_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_comm]

#print axioms layer_response
#print axioms layer_initial
#print axioms layer_word

end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
