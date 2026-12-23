import OrdersRemoveTotal

/-! The projected output keeps one packet and works
for every sufficiently large choice of the period gap.
The new coefficients have scaled defects on the full
complementary projections of the retained domain. -/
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

open Packet.Rate (totalBase totalCutoff threshold totalDensity totalError initialMass)

def Peeled (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (e m₀ w₀ T₀ c R₀ H₀ v₀ m₁ : ℕ) :=
  ∃ T : Joint.Chart.Data u (2^N) ((2^e)^7) Q.visible.X, ∃ M : Q.Tables e T,
  ∃ d : ℕ, ∃ X : ZMod p → Vec d,
    ∃ F₀ : Fresh M X m₀ (2^T₀) (2^c), ∃ P₀ : Packet M (w₀+e) k,
      Packet.Complete F₀ w₀ P₀ ∧
      ∃ U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) (t^b) (2*R₀),
        ∀ T₁ : ℕ, H₀ ≤ T₁ →
        ∀ W : Submodule ℝ (Vec U.d), Gap U.B W (2^T₁) →
          Packet.Accepted U W univ v₀ m₁

set_option maxHeartbeats 4800000 in
theorem peeled {B₀ e₀ m₀ w₀ T₀ c R₀ : ℕ}
    (h : Q.Prepared (e₀*t^b) (m₀*t^b) (w₀*t^b) (T₀*t^b) (c*t^b) R₀)
    (hF : Separate3 D F) (ht : 1 ≤ t^b) (hw : 3 ≤ w₀*t^b)
    (hr : m₀*t^b*(2*R₀) ≤ 2^(initialMass (e₀*t^b) (m₀*t^b)))
    (hK : totalBase B₀ e₀ m₀ ≤ T₀) (hC : 7*T₀ ≤ c) (hC' : totalCutoff B₀ e₀ m₀ ≤ c)
    (hA : Packet.Rate.All p B₀ (initialMass (e₀*t^b) (m₀*t^b)) (m₀*t^b)) :
    Q.Peeled (e₀*t^b) (m₀*t^b) (w₀*t^b) (T₀*t^b) (c*t^b) R₀
      (Packet.Rate.threshold B₀ e₀ m₀ 1 T₀*t^b) (totalDensity B₀ e₀ m₀*t^b)
      (totalError B₀ e₀ m₀ 1 T₀*t^b) := by
  obtain ⟨T',M',d',X₁,F₁,P₁,hP,U,h₀⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Packet.Rate.total B₀ e₀ m₀ T₀ ht
  have hd := (Nat.mul_le_mul F₁.lifted.size U.rank).trans hr
  have hk := h₁.trans (Nat.mul_le_mul_right _ hK)
  have hc := h₂.trans (Nat.mul_le_mul_right _ hC')
  have hc₀ := Nat.mul_le_mul_right (t^b) hC
  rw [mul_assoc] at hc₀
  refine ⟨T',M',d',X₁,F₁,P₁,hP,U,?_⟩
  intro T₁ hT W hW
  exact (Packet.run_axes h₀ hW hF hP hw hd hk hc₀ hc (h₃.trans hT) hA).weaken h₄ h₅

#print axioms peeled
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
