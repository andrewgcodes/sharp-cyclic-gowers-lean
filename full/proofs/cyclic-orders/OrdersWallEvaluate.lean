import OrdersWallProject

/-! The projected expression is additive on the real
matrix input. In particular it commutes with all the signed
slots, keeping the same common multiplier. -/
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
variable {f : I → ℝ} {y : I → Mixed d δ} (U : Padded.Model y f a R₀)
  (W : Submodule ℝ (Vec U.d))

def asMap : ℝ × Float d δ →+ Space U.B W :=
  (project U.B W).comp (AddMonoidHom.mk'
    (fun x : ℝ × Float d δ => pairValue U x.1 x.2)
    (fun x y => by
      apply Prod.ext
      · exact smul_add U.D x.1 y.1
      exact map_add (readout U) _ _))

omit [Fintype I] in
theorem error_eval {J : Type} [Fintype J] (g : J → ℝ) (v : J → Float d δ) (w : J → ℤ) :
    eval (fun i => error U W (g i) (v i)) w = error U W (eval g w) (eval v w) := by
  change eval (fun i => asMap U W (g i,v i)) w = asMap U W (eval g w,eval v w)
  rw [Menu.eval_map]
  apply congrArg
  apply Prod.ext <;> simp [eval,Prod.fst_sum,Prod.snd_sum]

omit [Fintype I] [Fact (Nat.Prime p)] in
theorem slots (q : Pairs p) (g : ZMod p → ℝ) (v : ZMod p → Float d δ) :
    Slots q.ends q.weights (fun x => error U W (g x) (v x)) =
      error U W (Slots q.ends q.weights g) (Slots q.ends q.weights v) :=
  error_eval U W (g ∘ q.ends) (v ∘ q.ends) q.weights

#print axioms slots
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
