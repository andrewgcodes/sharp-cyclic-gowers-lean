import OrdersAlignCount

/-! A tested word on the final chart qualifies for both
historical orientations. Its old coarse tags match in pairs. -/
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
open Cube (pr)
variable {F₀}

structure Legal (F₀ : Fresh M X' m' K' C') (g' : ℕ) (q : Pairs p) : Prop where
  short : cost q.weights ≤ 2^g'
  room : 10*(2^g') ≤ 2^Z.board.b
  zero : q.value X' = 0
  same : ∀ i, F₀.basis.coarse (q.plus i) = F₀.basis.coarse (q.minus i)

namespace Legal
variable {q : Pairs p} (h : Legal F₀ g' q)
include h

lemma coarse (i) : T.coarse (q.plus i) = T.coarse (q.minus i) :=
  F₀.old_coarse (h.same i)

theorem valid (o : Fin 6) :
    (Y.clocks.tasks o).valid (q.ends,q.weights) ∧ q.value (Y.pair.Z o) = 0 := by
  have hb (i) : (q.weight i).natAbs ≤ (0+1)^5*2^g' := by
    rw [zero_add,one_pow,one_mul]
    have he : (q.weights (i.castAdd 5)).natAbs = (q.weight i).natAbs := by
      rw [Pairs.weights,Fin.append_left]
    rw [← he]
    exact (single_le_sum (f:=fun i => (q.weights i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ _)).trans h.short
  exact Q.visible.visible (B:=0) (s:=2^g') (by simpa using h.room) o q hb
    (F₀.all.original.zero q h.zero)

theorem often (o : Fin 6) (a : ZMod p)
    (hp : eps k ≤ pr (Star (M.S ∘ (Y.clocks.tasks o).order) a (q.ends,q.weights))) :
    Y.Often o a (q.ends,q.weights) := by
  refine ⟨(q.evaluation _).trans (h.valid o).2, hp.trans (Cube.pr_mono ?_)⟩
  exact fun _ he i => (M.sub _ (he i)).1.1.1

#print axioms valid
#print axioms often
end Legal
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
