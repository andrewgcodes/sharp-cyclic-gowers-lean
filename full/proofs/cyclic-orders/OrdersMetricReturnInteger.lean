import OrdersMetricReturnPacket

/-! A simultaneous restriction preserves both the
original line tests and their three new formulas. Each private
formula applies to its own companions on every retained triple. -/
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


variable {k₀ s₀ w₁ a₁ : ℕ}

set_option maxHeartbeats 2300000 in
theorem IntegerReturn.pairs (h : IntegerReturn U W v₀ m₀ k₀ s₀)
    (hpair : ∀ E : Point (ZMod p) → Prop,
      ∀ f : Fin 3 → ZMod p → ZMod p → Fin d → Space U.B W,
      eps v₀ ≤ pr E → (∀ i, Chosen (bundle (step U.B W) F₁.basis.weight) m₀ E i (f i)) →
      ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E z) ∧ eps w₁ ≤ pr S ∧
      ∀ i, ∃ a ≤ a₁, Nonempty (Witness
        (Joint.Scale.flatten (bundle (step U.B W) F₁.basis.weight) 1)
        (productMap d (project U.B W)) S i (f i) w₁ a)) :
    PairReturn U W w₁ m₀ k₀ s₀ w₁ a₁ := by
  obtain ⟨n,hn,hb,B,E,hE,he,hF,hg,hc,a,ha,V,z,hz,hc',hu⟩ := h
  obtain ⟨S,hs,hS,hw⟩ := hpair E _ he hc
  refine ⟨n,hn,hb,B,S,fun x hx => hE _ (hs _ hx),hS,hF.restrict hs,
    fun i => (hg i).restrict hs,fun i => ?_,hw,
    a,ha,V,z,hz,hc',fun x hx => hu x (hs x hx)⟩
  simpa only [one_smul] using (hc i).move hs (show 1 ≤ 2^0 by decide) (show 0+m₀ ≤ m₀ by omega)

#print axioms IntegerReturn.pairs
end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
