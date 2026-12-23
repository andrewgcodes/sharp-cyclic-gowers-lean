import OrdersMetricReturnOne

/-! The individual formulas are fixed before choosing
the true input triple. All lower lifts, the real coordinate
and the top congruences use the same three denominators. -/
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

variable (U W) in
def Decoded (v m k₀ s₀ w₁ a₁ : ℕ) (L : ℝ) :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^m ∧ ∃ (B : Slopes p d (Space U.B W)) (E : Point (ZMod p) → Prop),
    (∀ z, E z → M.S z) ∧ eps v ≤ pr E ∧ Separate3 E F ∧
    (∀ i, Refine.Good X' m' E i) ∧
    ∃ l' : Fin 3 → ℕ, (∀ i, l' i ≤ a₁) ∧
    ∃ R₁ : ∀ i, View F₁ U W E B i w₁ (l' i),
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ n₁ ≤ 2^(3*w₁) ∧ (∀ i, (R₁ i).D ∣ n₁) ∧
    ∃ a ≤ k₀, ∃ (V : Fin a → ℝ) (z : Point (Coeff d) → Fin a → ℤ),
      (∀ y i, (z y i).natAbs ≤ 2^s₀) ∧
      (Cube.values (z ∘ tags F₁.basis.coarse)).card ≤ 2^(labelBits c₀ d) ∧
      ∀ x, E x → ∃ (w : ∀ i, Vec (l' i)) (v : Vec U.d),
      (∀ i, w i = (R₁ i).gate (companion i x)) ∧ (∀ i, fitsAt (R₁ i) x (w i)) ∧ ‖v‖ ≤ topRadius U.d d n₁ w₁ T₀ m L ∧
      read U.B v = (n₁*n) • (U.D • F x) -
        (∑ i, (contractAt (R₁ i) n₁ x (w i)).1) - n₁ • ev V (z (tags F₁.basis.coarse x)) ∧
      Coord.integral (v - ((n₁*n) • readout U (inputAt F₁ univ x) -
        ∑ i, (contractAt (R₁ i) n₁ x (w i)).2))

set_option maxHeartbeats 3100000 in
theorem PairReturn.decode (h : PairReturn U W v₀ m₀ k₀ s₀ w₁ a₁)
    (hT : 1 ≤ T₀) (hc : 7*T₀ ≤ c₀) (hg : Gap U.B W L) :
    Decoded U W v₀ m₀ k₀ s₀ w₁ a₁ L := by
  obtain ⟨n,hn,hn',B,E,hE,he,hF,hh,_,hR,a,ha,V,z,hz,hsize,hfit⟩ := h
  choose l' hl hW using hR
  let R₁ (i : Fin 3) := Classical.choice (hW i)
  obtain ⟨n₁,h₁,h₂,h₃⟩ := MetricWord.multiplier (fun i => (R₁ i).D)
    (fun i => (R₁ i).lo) (fun i => (R₁ i).hi)
  refine ⟨n,hn,hn',B,E,hE,he,hF,hh,l',hl,R₁,n₁,h₁,h₂,h₃,a,ha,V,z,hz,hsize,?_⟩
  intro x hx
  exact decode_one (n₂:=n) (m₀:=m₀) R₁ hT hc hg h₃ hx (hfit x hx)

#print axioms PairReturn.decode
end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
