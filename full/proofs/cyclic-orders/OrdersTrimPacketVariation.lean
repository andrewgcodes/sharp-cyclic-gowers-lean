import OrdersTrimPacketSwitch

/-! Subtracting the uncorrected slope gives small
variation between any two same-coarse inputs on a fixed line.
The state stores the corrected slope in the next index. -/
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
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}
variable {F₀} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open TripleSlope (companion entry Law)

def ConstantOn (ρ : Vec U.d →+ Space U.B W) (n : ℕ)
    (i : Fin 3) (tag : ZMod p → Coeff d)
    (f : Point (ZMod p) → Space U.B W) (D : Point (ZMod p) → Prop) :=
  ∀ x y, D x → D y → companion i x = companion i y → tag (entry i x) = tag (entry i y) →
    Close ρ (2^n) (f x-f y)

theorem advance (n : ℕ) {i : Fin 3} {S : Axes} (hi : i ∉ S)
    (B₀ : Slopes p d (Space U.B W)) {E₀ : Point (ZMod p) → Prop}
    (hL : TripleSlope.Law (step U.B W) h F₀.basis.fine F₀.basis.coarse (state U W n S B₀) E₀ i) :
    ∃ f : ZMod p × ZMod p → Coeff d →+ Space U.B W,
      ConstantOn U W (step U.B W) (h+1) i F₀.basis.coarse
        (state U W n (insert i S) (corrected U W B₀ f n i)) E₀ := by
  obtain ⟨f,b,hf⟩ := hL
  refine ⟨f,?_⟩
  intro x y hx hy hp ht
  have he := Rectify.sub (hf x hx) (hf y hy)
  rw [hp,ht] at he
  rw [state_switch U W B₀ f n hi,state_switch U W B₀ f n hi,hp]
  convert he using 1
  · rw [pow_succ];ring
  abel

#print axioms advance
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
