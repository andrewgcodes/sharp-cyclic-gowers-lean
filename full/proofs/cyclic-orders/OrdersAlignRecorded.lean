import OrdersAlignStack

/-! Each measured table already works on the common domain.
Keep its actual domain explicit so that every endpoint of a
written word can be checked independently. -/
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

structure Recorded (o : Fin 6) (S : Point (ZMod p) → Prop)
    (tag : ZMod p → Coeff Q.visible.dim) (e : ℕ) where
  mult : ℕ
  pos : 1 ≤ mult
  small : mult ≤ 2^e
  E : ZMod p × ZMod p → Prop
  sub : ∀ a x y, S (Y.turn o (x,a,y)) → E (a,x)
  left : ℕ
  right : ℕ
  base : Coeff Q.visible.dim → Coeff Q.visible.dim → Fin Z.board.count → ℝ
  graph : Menu.Plane p left right (Q.coefficients o).list.d e E
    (fun a x => mult • (Y.clocks.tasks o).q a x - base (tag a) (tag x))
  columns : graph.U = (Q.coefficients o).list.U

variable {Q}
theorem record {o e} {S : Point (ZMod p) → Prop} {tag : ZMod p → Coeff Q.visible.dim}
    (h : Q.Holds o S tag e e) : Nonempty (Q.Recorded o S tag e) := by
  obtain ⟨q,hq,hq',E₀,he,r,s,g,M,hM⟩ := h
  exact ⟨⟨q,hq,hq',E₀,he,r,s,g,M,hM⟩⟩

#print axioms record
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
