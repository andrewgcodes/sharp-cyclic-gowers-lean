import OrdersResidueProjected

/-! Bound the transverse discrepancy of the coarse
function by four point errors and the three evaluated
coefficient errors. -/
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
variable {B₀ v₀ m₀ a₀ T₀ c₀ R₀ : ℕ}
  {F₁ : Fresh M X' m' (2^T₀) (2^c₀)} {P₀ : Packet M (g'+e) k}
  {U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a₀ R₀}
  {W : Submodule ℝ (Vec U.d)}

open Refine (Inside Chosen tags)
open Joint.Scale (bundle)
open Joint.Preserve (Fixed Laws)
open TripleSlope (entry companion)
open NearFour.Slope (alt4 Quad)
variable {n₀ : ℕ} {B₀ : Slopes p d (Space U.B W)}

variable {G₀ E₀ : Type} [AddCommGroup G₀] [NormedAddCommGroup E₀]
    {ρ : E₀ →+ G₀} {q : Point (ZMod p)}

lemma alternating_close {f g : ZMod p → G₀} {D : ZMod p → Prop} (hq : Quad D q)
    (h : ∀ t, D t → Close ρ L (f t - g t)) :
    Close ρ (L+L+(L+L)) (alt4 f q - alt4 g q) := by
  have hh := Rectify.sub ((h _ hq.1).add (h _ hq.2.1))
    ((h _ hq.2.2.1).add (h _ hq.2.2.2))
  unfold alt4
  convert hh using 1
  abel

lemma line_error {f g : ZMod p → G₀} {D₀ : ZMod p → Prop} (hq : Quad D₀ q)
    (v : Fin 3 → ZMod p → G₀)
    (h : ∀ t, D₀ t → Close ρ (2^(m₀+2)) (f t - (∑ i, v i t) - g t))
    (hv : ∀ i, Close ρ (2^m₀) (alt4 (v i) q)) :
    Close ρ (2^(m₀+5)) (alt4 g q - alt4 f q) := by
  have h₀ := alternating_close (f:=fun t => f t - ∑ i, v i t) (g:=g) hq h
  have h₁ := Joint.Scale.sum_close ρ _ _ hv
  rw [Fintype.card_fin,Nat.cast_ofNat] at h₁
  have hh := (h₀.add h₁).neg
  apply Close.mono _ (show
    (2:ℝ)^(m₀+2)+2^(m₀+2)+(2^(m₀+2)+2^(m₀+2))+3*2^m₀ ≤ 2^(m₀+5) by
      rw [pow_add,pow_add];linarith only [show (0:ℝ) < 2^m₀ by positivity])
  simp only [alt4,sum_sub_distrib,sum_add_distrib] at hh ⊢
  convert hh using 1
  abel

#print axioms line_error
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
