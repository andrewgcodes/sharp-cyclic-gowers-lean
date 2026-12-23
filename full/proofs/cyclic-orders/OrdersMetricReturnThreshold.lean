import OrdersMetricReturnPlan

/-! Choose the prime threshold before the output
coefficients and after the polynomial dimension and bit
bounds. A single density exponent works for all three slots. -/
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


theorem companions_at (b₁ A₁ B₁ D₁ : ℕ) (hb : 1 ≤ b₁) (ha : 1 ≤ A₁) :
    ∃ C₁ N₁ : ℕ, 1 ≤ C₁ ∧ ∀ t₁ ≥ N₁, ∃ H₁ : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], H₁ ≤ p → ∀ {v₂ m₂ : ℕ},
      v₂ ≤ A₁*t₁^b₁ → m₂ ≤ B₁*t₁^b₁ →
      PairAt p v₂ m₂ (C₁*t₁^(b₁+1)) (C₁*t₁^b₁) (D₁*t₁^(3*b₁+2)) := by
  obtain ⟨C₁,N₁,hC,h⟩ := Packet.companions (b₁+1) (B₁+1)
  obtain ⟨N₂,hN⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small D₁ (3*b₁+2))
  refine ⟨C₁*A₁,N₁+N₂+A₁,by exact Nat.mul_pos hC ha,?_⟩
  intro t₁ ht
  let v₁ := A₁*t₁^b₁
  have hv : t₁ ≤ v₁ := (Nat.le_self_pow (by omega : b₁ ≠ 0) t₁).trans (Nat.le_mul_of_pos_left _ ha)
  have h' : v₁ ≤ t₁^(b₁+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨H₁,hH⟩ := h (by omega) hv h'
  refine ⟨H₁,?_⟩
  intro p _ hp v₂ m₂ hv₂ hm₂ d₁ r₁ hd V W u E f hE hf
  have hh : v₁ ≤ (B₁+1)*v₁ := Nat.le_mul_of_pos_left _ (by omega)
  have hsize := (hd.trans (hN t₁ (by omega))).trans
    (Nat.pow_le_pow_right (by decide) (hv.trans hh))
  have hm : m₂ ≤ (B₁+1)*v₁ := hm₂.trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ ha))
  have hr := hH hp hsize hm V W u E f ((eps_le hv₂).trans hE) hf
  rw [show C₁*A₁*t₁^(b₁+1) = C₁*v₁*t₁ by unfold v₁;rw [pow_succ];ring,
      show C₁*A₁*t₁^b₁ = C₁*v₁ by unfold v₁;ring]
  exact hr

#print axioms companions_at
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
