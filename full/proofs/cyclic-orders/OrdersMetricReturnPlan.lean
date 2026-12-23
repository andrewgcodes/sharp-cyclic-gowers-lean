import OrdersMetricReturnInteger
import OrdersGainJoint

/-! A common restriction carries all three scaled
companion formulas. The fine chart, the integer dictionary
and the old period cutoff are unchanged. -/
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

def WithPairs (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (e m₀ w₀ T₀ c R₀ H₀ v₀ m₁ k₀ s₀ a₁ : ℕ) :=
  ∃ T : Joint.Chart.Data u (2^N) ((2^e)^7) Q.visible.X, ∃ M : Q.Tables e T,
  ∃ d : ℕ, ∃ X : ZMod p → Vec d,
    ∃ F₀ : Fresh M X m₀ (2^T₀) (2^c), ∃ P₀ : Packet M (w₀+e) k,
      Packet.Complete F₀ w₀ P₀ ∧
      ∃ U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) (t^b) (2*R₀),

        ∃ W : Submodule ℝ (Vec U.d), Gap U.B W (2^H₀) ∧
          Packet.PairReturn U W v₀ m₁ k₀ s₀ v₀ a₁


open MetricWord (Witness productMap)
open Drift (project)
open Joint.Scale (bundle)

def PairAt (p v m a w R : ℕ) [Fact (Nat.Prime p)] :=
  ∀ {d₁ r₁ : ℕ}, d₁*r₁ ≤ R →
    ∀ (V : Vec r₁) (W : Submodule ℝ (Vec r₁)) (u : Fin d₁ → ℕ)
      (E : Point (ZMod p) → Prop) (f : Fin 3 → ZMod p → ZMod p → Fin d₁ → Space V W),
      eps v ≤ pr E → (∀ i, Refine.Chosen (bundle (step V W) u) m E i (f i)) →
      ∃ S : Point (ZMod p) → Prop, (∀ z, S z → E z) ∧ eps w ≤ pr S ∧
      ∀ i, ∃ l ≤ a, Nonempty (Witness (Joint.Scale.flatten (bundle (step V W) u) 1)
        (productMap d₁ (project V W)) S i (f i) w l)

set_option maxHeartbeats 3000000 in
theorem WithWord.read {m₀ w₀ T₀ c R₀ H₀ v₀ k₀ s₀ a₁ w₁ R₁ : ℕ}
    (h : Q.WithWord e m₀ w₀ T₀ c R₀ H₀ v₀ m₁ k₀ s₀)
    (hp : PairAt p v₀ m₁ a₁ w₁ R₁) (hd : m₀*(2*R₀) ≤ R₁) :
    Q.WithPairs e m₀ w₀ T₀ c R₀ H₀ w₁ m₁ k₀ s₀ a₁ := by
  obtain ⟨T,M,d,X,F₀,P₀,hc,U,W,hW,hI⟩ := h
  refine ⟨T,M,d,X,F₀,P₀,hc,U,W,hW,hI.pairs ?_⟩
  exact hp ((Nat.mul_le_mul F₀.lifted.size U.rank).trans hd) U.B W F₀.basis.weight

#print axioms WithWord.read
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
