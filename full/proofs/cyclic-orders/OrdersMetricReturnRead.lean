import OrdersMetricReturnUndo

/-! Evaluate the ordinary lifts of the companion
coordinates and use the actual fine integer vector in the
remaining slot. One tuple of residues works for every entry. -/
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


variable (F₁ U W) in
abbrev View (E : Point (ZMod p) → Prop) (B : Slopes p d (Space U.B W))
    (i : Fin 3) (w₁ a₁ : ℕ) :=
  Witness (Joint.Scale.flatten (bundle (step U.B W) F₁.basis.weight) 1)
      (productMap d (project U.B W)) E i (Refine.column F₁.basis (B i)) w₁ a₁

variable {i : Fin 3} (R₁ : View F₁ U W D' F₂ i w₁ a₁)

def readAt (x : Point (ZMod p)) (w : Vec a₁) :=
  let z := companion i x
  (MetricWord.main R₁.P R₁.W).eval (R₁.X z.1) (R₁.Y z.2) + R₁.W w

def fitsAt (x : Point (ZMod p)) (w : Vec a₁) :=
  let z := companion i x
  ‖w‖ ≤ (2:ℝ)^w₁ ∧
    ∀ j, ∃ a : ℤ, w j - (MetricWord.residue R₁.P j).eval (R₁.X z.1) (R₁.Y z.2) = a

def contractAt (q : ℕ) (x : Point (ZMod p)) (w : Vec a₁) :=
  (q/R₁.D) • evaluate (F₁.basis.fine (entry i x)) (readAt R₁ x w)

theorem read_one (hT : 1 ≤ T₀) (hc : 7*T₀ ≤ c₀) (hq : R₁.D ∣ n₁)
    {x : Point (ZMod p)} (hx : D' x) :
    ∃ w : Vec a₁, w = R₁.gate (companion i x) ∧ fitsAt R₁ x w ∧
      Close (step U.B W) (n₁*(d*(((((2^T₀)^2)^10:ℕ):ℝ)*2^w₁)))
        (n₁ • subtracting F₁ F₂ i x - project U.B W (contractAt R₁ n₁ x w)) := by
  have hK : 2 ≤ (2:ℕ)^T₀ := Nat.le_self_pow (by omega) _
  have hC : (2^T₀)^7 ≤ (2:ℕ)^c₀ := by
    rw [← pow_mul,mul_comm T₀]
    exact Nat.pow_le_pow_right (by decide) hc
  obtain ⟨w,hg,hw,hi,he⟩ := MetricWord.contract F₁.basis hK hC R₁ x hx
  exact ⟨w,hg,⟨hw,hi⟩,MetricWord.clears hq he⟩

#print axioms read_one
end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
