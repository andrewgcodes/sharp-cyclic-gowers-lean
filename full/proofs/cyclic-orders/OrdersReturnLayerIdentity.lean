import OrdersReturnLayerBuild

/-! The two components of the common contraction
have opposite signs in the exact output and in the residue.
The dictionary contributes only to the exact output. -/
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


set_option maxHeartbeats 2200000 in
lemma layer_exact {h₀ : ℕ}
    (h : ∀ x, D' x → ∃ (y : ∀ i, Vec (l' i)) (v : Vec U.d),
      (∀ i, y i = (R₁ i).gate (companion i x)) ∧ ‖v‖ ≤ 2^h₀ ∧
      read U.B v = (q*n₂) • (U.D • F x) -
        (∑ i, (contractAt (R₁ i) q x (y i)).1) - q • ev V (z (tags F₁.basis.coarse x)) ∧
      Coord.integral (v - ((q*n₂) • readout U (inputAt F₁ univ x) -
        ∑ i, (contractAt (R₁ i) q x (y i)).2))) :
    (layerSheet R₁ q n₂ V z).Exact D' F h₀ := by
  intro x hx
  obtain ⟨y,v,hy,hv,hr,hi⟩ := h x hx
  have hs := layer_response R₁ q n₂ V z x
  simp only [← hy] at hs
  refine ⟨v,hv,?_,?_⟩
  · rw [hs,Prod.fst_sum,layer_word]
    change (q*n₂*U.D) • F x = _ + read U.B v + _
    rw [hr,mul_smul]
    abel
  · rw [hs,Prod.snd_sum,layer_initial]
    exact hi

#print axioms layer_exact

end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
