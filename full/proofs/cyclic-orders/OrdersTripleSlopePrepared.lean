import OrdersTripleSlopePrimal

/-! Fit a triple on the final lattice chart, uniformly in
the later gap exponent. The full hidden and coarse kernel
tests remain available for subsequent subdomains. -/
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

open Packet (third)

def Prepared (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (e m₀ w₀ T₀ c R₀ : ℕ) :=
  ∃ T : Joint.Chart.Data u (2^N) ((2^e)^7) Q.visible.X, ∃ M : Q.Tables e T,
  ∃ d : ℕ, ∃ X : ZMod p → Vec d,
    ∃ F₀ : Fresh M X m₀ (2^T₀) (2^c), ∃ P₀ : Packet M (w₀+e) k,
      Packet.Complete F₀ w₀ P₀ ∧
      ∃ U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) (t^b) (2*R₀),
        ∀ T₁ : ℕ, 3025*T₀+8*(3*t^b+1)+7 ≤ T₁ → Packet.Balanced U T₁

set_option maxHeartbeats 3200000 in
theorem prepare {m₀ w₀ T₀ c j₀ R₀ : ℕ}
    (h : Q.recovered e m₀ w₀ j₀ R₀)
    (hP : Packet.third e m₀ ≤ T₀) (hw : 27*T₀+4 ≤ w₀) (hk : 90*T₀+1 ≤ k)
    (hc : 7*T₀ ≤ c) (hj : 9*c ≤ j₀*t^b) :
    Q.Prepared e m₀ w₀ T₀ c R₀ := by
  obtain ⟨h₀,T₁,M₁,d,X₁,h₁⟩ := h
  have hm : m₀+1 ≤ T₀ := by unfold Packet.third at hP;omega
  have hp : 2 ≤ 2^T₀ := Nat.le_self_pow (by omega) _
  have hC : (2^T₀)^7 ≤ 2^c := by rw [← pow_mul,mul_comm T₀];exact Nat.pow_le_pow_right (by decide) hc
  have hj' : (2^c)^9 ≤ 2^(j₀*t^b) := by rw [← pow_mul,mul_comm c];exact Nat.pow_le_pow_right (by decide) hj
  obtain ⟨F₁,P₁,hp₁,⟨U⟩⟩ := h₁ (2^T₀) (2^c) hp hC
    (Nat.pow_le_pow_right (by decide) (by omega)) hj'
  exact ⟨T₁,M₁,d,X₁,F₁,P₁,hp₁,U,fun _ hL => Packet.balance U hp₁ (by rw [Z.words];exact h₀) hC hP hw hk hL⟩

#print axioms prepare
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
