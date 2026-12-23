import OrdersPlaneIdentity
import OrdersScaleCosts

/-! Choose both affine lifting thresholds and keep the
ordinary and metric budgets explicit. -/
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

def second (P N H u s : ℕ) :=
  secondCost u (error P N H) (94*s) (pairCost s) (pairError s (error P N H))

def denBits (N u s m₁ m₂ : ℕ) :=
  totalBits (cost₁ N u s) m₁ m₂ (pairCost s)

def radiusBits (P N H u s m₁ m₂ : ℕ) :=
  errorBits (cost₁ N u s) m₁ m₂ (error P N H) u (pairCost s) (second P N H u s)

def lowBits (N u s m₁ m₂ : ℕ) :=
  N + cutoffBits (cost₁ N u s) m₁ m₂ u (94*s)

def gapBits (P N H u s m₁ m₂ : ℕ) :=
  (3025*N+8*H+7)+(2000000*s+error P N H+100) +
    metricBits (cost₁ N u s) m₁ m₂ (error P N H) (second P N H u s)

def entryBits (P N H u s m₁ m₂ l₀ : ℕ) :=
  m₁+m₂+u+radiusBits P N H u s m₁ m₂+u+l₀+2

def keepBits (N u s m₁ m₂ : ℕ) :=
  Joint.Scale.density (cost₁ N u s) m₁ m₂

theorem precompute :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ i : ℕ, 1 ≤ i → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      let b₁ := A*(i+1)
      AffineAt (i+1) b₁ p ∧
      AffineAt (remaining i b₁+1) (A*(remaining i b₁+1)) p := by
  obtain ⟨A,hA,h⟩ := Joint.Scale.affine_at
  refine ⟨A,hA,fun i hi => ?_⟩
  obtain ⟨R,hR⟩ := h (i+1) (by omega)
  obtain ⟨T,hT⟩ := h (remaining i (A*(i+1))+1) (by unfold remaining;omega)
  exact ⟨max R T,fun {_} _ hp => ⟨hR (le_of_max_le_left hp),hT (le_of_max_le_right hp)⟩⟩

lemma entry_bound {d i u l : ℕ} (hd : d ≤ 2^u)
    (he : i+u+l+2 ≤ B) :
    2^i + d*(2:ℝ)^l + 1 ≤ 2^B := by
  have h₁ := Joint.Chart.Data.Size.dy i
  have h₂ := (Joint.Chart.Data.Size.num _ hd).mul (Joint.Chart.Data.Size.dy l)
  have h₃ : Joint.Chart.Data.Size 0 1 := ⟨by norm_num,by norm_num⟩
  exact (((h₁.add h₂).add h₃).up (by omega)).le

#print axioms precompute
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
