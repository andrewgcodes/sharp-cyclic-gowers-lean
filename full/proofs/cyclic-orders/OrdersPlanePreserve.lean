import OrdersPlaneResize

/-! Keep a pair formula on every occupied triple. Restricting
the triples does not change the formula, its domain of validity,
or the coefficients of its integral readout. -/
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

def Holds (o : Fin 6) (S : Point (ZMod p) → Prop)
    (tag : ZMod p → Coeff Q.visible.dim) (e j : ℕ) :=
  let V := (Q.coefficients o).list
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^e ∧
  ∃ E : ZMod p × ZMod p → Prop,
    (∀ a x y, S (Y.turn o (x,a,y)) → E (a,x)) ∧
    ∃ (r' s' : ℕ) (g : Coeff Q.visible.dim → Coeff Q.visible.dim → Fin Z.board.count → ℝ),
    ∃ M : Menu.Plane p r' s' V.d j E
      (fun a x => q • (Y.clocks.tasks o).q a x - g (tag a) (tag x)),
      M.U = V.U

theorem Holds.mono {o : Fin 6} {S T : Point (ZMod p) → Prop}
    {tag : ZMod p → Coeff Q.visible.dim} {e j : ℕ}
    (h : Q.Holds o S tag e j) (ht : ∀ z, T z → S z) :
    Q.Holds o T tag e j := by
  obtain ⟨q,hq,hq',E,he,h'⟩ := h
  exact ⟨q,hq,hq',E,fun a x y hz => he a x y (ht _ hz),h'⟩

theorem restore {o : Fin 6} {S : Point (ZMod p) → Prop}
    {T : Joint.Chart.Data u (2^N) C Q.visible.X} {e i j : ℕ}
    (h : Q.Indexed o (S ∘ Y.turn o) T e i j) :
    ∃ S' : Point (ZMod p) → Prop, (∀ z, S' z → S z) ∧ eps (i+(v+1)) ≤ pr S' ∧
      Q.Holds o S' T.coarse e j := by
  obtain ⟨q,hq,hq',E,he,hp,hM⟩ := h
  let D := fun z : Point (ZMod p) => E (z.2.1,z.1) ∧ S (Y.turn o z)
  have hD : eps (i+(v+1)) ≤ pr D := Joint.Plane.restore he hp
  refine ⟨D ∘ (Y.turn o).symm,?_,hD.trans_eq (Cube.pr_equiv (Y.turn o).symm D).symm,
    q,hq,hq',E,?_,hM⟩
  · intro z hz
    simpa using hz.2
  intro a x y hy
  rw [Function.comp_apply,Equiv.symm_apply_apply] at hy
  exact hy.1

#print axioms restore
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
