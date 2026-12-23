import OrdersReturnLayerIdentity

/-! The auxiliary side length of the dictionary, its
cardinality, the chart height and the three multiplier factors
are controlled simultaneously. The number of dictionary
coordinates does not enter the top rank. -/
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


set_option maxHeartbeats 2300000 in
lemma layer_bounded {h₀ : ℕ}
    (hD : ∀ x, D' x → M.S x)
    (hq : 1 ≤ q) (hq' : q ≤ 2^(3*w₁)) (hn : 1 ≤ n₂) (hn' : n₂ ≤ 2^m₀)
    (hl : ∀ i, l' i ≤ a₁) (ha : a ≤ k₀)
    (hz : ∀ t i, (z t i).natAbs ≤ 2^s₀)
    (hsize : (Cube.values (z ∘ tags F₁.basis.coarse)).card ≤ 2^(labelBits c₀ d))
    (hh : e + m' + 3*(c₀*9+2) + 3*w₁ + m₀ + 2*a₀ + s₀ ≤ h₀) :
    (layerSheet R₁ q n₂ V z).Bounded D' h₀ (r+a₁) R₀ k₀ := by
  have hm : m' ≤ h₀ := by omega
  have hc : 3*(c₀*9+2) ≤ h₀ := by omega
  have hw : w₁ ≤ h₀ := by omega
  have he : e ≤ h₀ := by omega
  refine ⟨F₁.lifted.mono hm,F₁.clock,Response.read_coarse F₁.basis,?_,
    Nat.mul_pos (Nat.mul_pos hq hn) U.lower,?_,fun i =>
      (originals_valid M i).mono he hD,fun i =>
      (originals_width (Q:=Q) i).trans (Nat.le_add_right _ _),fun i =>
      (new_valid (R₁ i)).mono hw (fun _ hx => hx),fun i =>
      (hl i).trans (Nat.le_add_left _ _),U.rank,ha,?_,?_⟩
  · intro t i
    apply (F₁.basis.parts.large t i).trans
    apply Int.ofNat_le.mpr
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul (Nat.mul_le_mul hq' hn') U.upper).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact fun t i => (hz t i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · apply hsize.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [labelBits,← mul_assoc,sq]
    exact Nat.mul_le_mul hc (F₁.lifted.size.trans hm)

#print axioms layer_bounded

end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
