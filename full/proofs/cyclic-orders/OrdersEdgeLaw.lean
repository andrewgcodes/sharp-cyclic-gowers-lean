import OrdersEdgePrice

/-! The two low-completion exceptions are charged on
the full companion pair space for each fixed test. -/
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
open Catalogue (Tested width rate count)

def evaluation (i : Fin 3) (y : ZMod p × ZMod p) :=
  residual U W ∘ point i y.1 y.2

def sectionAt (M : Q.Tables e T) (i : Fin 3) (y : ZMod p × ZMod p) (x : ZMod p) :=
  M.S (point i y.1 y.2 x)

set_option maxHeartbeats 2600000 in
theorem law (hc : Complete F₀ g' P₀) (i : Fin 3)
    (hr : 10*2^g' ≤ 2^Z.board.b) (hs : 1 ≤ s) (h₁ : 10*((B+1)^5*s) ≤ 2^g')
    (D₀ : ZMod p × ZMod p → Prop) (P' : ZMod p × ZMod p → ZMod p → Prop)
    (hp : ∀ y x, P' y x → sectionAt M i y x)
    (hR : (2:ℝ)^(24*a+6) ≤ R) (hτ : 2*eps k ≤ eps h) :
    Tested (step U.B W) B s R (eps h) D₀ P' X' (evaluation U W i) F₀.basis.vec := by
  refine ⟨hs,?_⟩
  intro q hw hm
  by_cases hq : q.value X' = 0
  · have hl : Legal F₀ g' q :=
      ⟨(length_of_pair hw).trans h₁,hr,hq,matched F₀ hm⟩
    obtain ⟨S,hS,he⟩ := tests U W hc i q hl
    refine le_trans (Cube.pr_mono ?_) (hS.loss.trans hτ)
    rintro y ⟨_,hy,_,h'⟩
    exact ⟨fun j => hp y _ (hy j),fun hy' => h' ((he _ _ hy').mono hR)⟩
  apply le_trans (Cube.pr_mono (Q:=fun _ : ZMod p × ZMod p => False) ?_) ?_
  · exact fun _ hx => hq hx.2.2.1
  rw [Cube.pr_num,Counting.num_sum]
  simpa using (eps_pos h).le

#print axioms law
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
