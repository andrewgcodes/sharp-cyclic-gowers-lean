import OrdersTrimPacketDifference

/-! The change of input upon peeling is an exact additive
function of the fine row, determined by its two companions. -/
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

open TripleSlope (companion entry)

variable (M) in
def blockLift (i : Fin 3) (y : ZMod p × ZMod p) (d : ℕ) : Coeff d →+ Float d (dim Q) :=
  AddMonoidHom.mk' (fun v => Pi.single i (removeFine (complement M i y) v))
    (fun v w => by rw [map_add,Pi.single_add])

theorem split_input {i : Fin 3} {S : Axes} (hi : i ∉ S) (x : Point (ZMod p)) :
    inputAt F₀ S x = inputAt F₀ (insert i S) x +
      blockLift M i (companion i x) d (F₀.basis.fine (entry i x)) := by
  funext j
  by_cases he : j=i
  · subst j
    simp only [inputAt,blockLift,AddMonoidHom.mk'_apply,hi,mem_insert_self,not_true_eq_false,not_false_eq_true,
      Pi.add_apply,Pi.single_eq_same,comp_eval,locate]
    exact matrix_split F₀ _ _
  simp only [inputAt,blockLift,AddMonoidHom.mk'_apply,Pi.add_apply,Pi.single_eq_of_ne he,
    mem_insert,he,false_or,add_zero]

#print axioms split_input
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
