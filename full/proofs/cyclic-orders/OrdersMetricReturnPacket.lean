import OrdersMetricPairBundle
import OrdersGainWord

/-! Apply the companion theorem to the slope packet,
retaining all old equations and integer words on the same
new domain. The outer order of the original packet is unchanged. -/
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


variable (U W) in
def PairReturn (v m k₀ s₀ w₁ a₁ : ℕ) :=
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2^m ∧ ∃ (B : Slopes p d (Space U.B W)) (E : Point (ZMod p) → Prop),
    (∀ z, E z → M.S z) ∧ eps v ≤ pr E ∧ Separate3 E F ∧
    (∀ i, Refine.Good X' m' E i) ∧
    (∀ i, Chosen (bundle (step U.B W) F₁.basis.weight) m E i
      (Refine.column F₁.basis (B i))) ∧
    (∀ i, ∃ l ≤ a₁, Nonempty (Witness
      (Joint.Scale.flatten (bundle (step U.B W) F₁.basis.weight) 1)
      (productMap d (project U.B W)) E i (Refine.column F₁.basis (B i)) w₁ l)) ∧
    ∃ a ≤ k₀, ∃ (V : Fin a → ℝ) (z : Point (Coeff d) → Fin a → ℤ),
      (∀ y i, (z y i).natAbs ≤ 2^s₀) ∧
      (Cube.values (z ∘ tags F₁.basis.coarse)).card ≤ 2^(labelBits c₀ d) ∧
      ∀ x, E x → Close (step U.B W) (2^(m+3))
        (n • error U W (F x) (inputAt F₁ univ x) -
          (∑ i, subtracting F₁ B i x) - real U.B W (ev V (z (tags F₁.basis.coarse x))))


set_option maxHeartbeats 2500000 in
theorem companions (b₁ A₁ : ℕ) :
    ∃ C₁ N₁ : ℕ, 1 ≤ C₁ ∧ ∀ {v₁ t₁ : ℕ}, N₁ ≤ t₁ → t₁ ≤ v₁ → v₁ ≤ t₁^b₁ →
    ∃ H₁ : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], H₁ ≤ p →
    ∀ {d₁ r₁ m₂ : ℕ}, d₁*r₁ ≤ 2^(A₁*v₁) → m₂ ≤ A₁*v₁ →
    ∀ (V : Vec r₁) (W : Submodule ℝ (Vec r₁)) (u : Fin d₁ → ℕ)
      (E : Point (ZMod p) → Prop) (f : Fin 3 → ZMod p → ZMod p → Fin d₁ → Space V W),
      eps v₁ ≤ pr E → (∀ i, Chosen (bundle (step V W) u) m₂ E i (f i)) →
      ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E z) ∧ eps (C₁*v₁) ≤ pr S ∧
      ∀ i, ∃ a ≤ C₁*v₁*t₁, Nonempty (Witness (Joint.Scale.flatten (bundle (step V W) u) 1)
        (productMap d₁ (project V W)) S i (f i) (C₁*v₁) a) := by
  obtain ⟨C₁,N₁,hC,h⟩ := bundle_all b₁ A₁
  refine ⟨C₁,N₁,hC,?_⟩
  intro v₁ t₁ ht htv hv
  obtain ⟨H₁,hH⟩ := h ht htv hv
  refine ⟨H₁,?_⟩
  intro p _ hp d₁ r₁ m₂ hd hm V W u E f hE hf
  exact hH hp hd hm (step V W) u (project V W) (QuotientAddGroup.mk'_surjective _) E f hE hf

#print axioms companions
end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
