import OrdersWallLine2

/-! Read a real ten-slot test in the projected group.
The estimate is for each written word, with all its actual
endpoints and both completion bounds retained. -/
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

def residual (x : Point (ZMod p)) :=
  error U W (F x) (input F₀ x)

set_option maxHeartbeats 2400000 in
theorem member {z : Piece M (g'+e)} (hz : P₀.Member z) :
    Close (step U.B W) (2^(24*a+6)) (error U W z.sym.out (cast (written F₀ z))) := by
  obtain ⟨i,rfl⟩ := hz
  exact letter_close U W i

set_option maxHeartbeats 2400000 in
theorem real_entry {q : Pairs p} {i : Fin 3} {x y : ZMod p}
    (h : Legal F₀ g' q) {z : Piece M (g'+e)} (hz : P₀.Member z)
    (he : exactEntry M q i x y z) :
    Close (step U.B W) (2^(24*a+6)) (q.value (residual U W ∘ point i x y)) := by
  have hi : Slots q.ends q.weights (input F₀ ∘ point i x y) = cast (written F₀ z) := by
    fin_cases i
    · exact line0 h he
    · exact line1 h he
    exact line2 h he
  rw [← q.evaluation]
  change Close _ _ (Slots q.ends q.weights (fun t =>
    error U W ((F ∘ point i x y) t) ((input F₀ ∘ point i x y) t)))
  erw [slots U W q (F ∘ point i x y) (input F₀ ∘ point i x y),hi,← show z.sym.out = Slots q.ends q.weights (F ∘ point i x y) from he.1]
  exact member U W hz

theorem tests (hc : Complete F₀ g' P₀) (i : Fin 3) (q : Pairs p) (h : Legal F₀ g' q) :
    ∃ S, Joint.Core.Retained (row M i q) (eps k) S ∧ ∀ x y, S x y →
      Close (step U.B W) (2^(24*a+6)) (q.value (residual U W ∘ point i x y)) := by
  obtain ⟨S,hs,he⟩ := hc.2 i q h
  refine ⟨S,hs,?_⟩
  intro x y hx
  obtain ⟨z,hz,he'⟩ := he x y hx
  exact real_entry U W h hz he'

#print axioms real_entry
#print axioms tests
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
