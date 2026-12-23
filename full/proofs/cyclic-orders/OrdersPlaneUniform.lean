import OrdersPlaneAccount

/-! Enlarge the three pointwise budgets together, preserving
the same encoded table, generator list and integer residues. -/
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

set_option maxHeartbeats 1400000 in
theorem Holds.up {e j a : ℕ} {o : Fin 6} {S : Point (ZMod p) → Prop}
    {tag : ZMod p → Coeff Q.visible.dim} (h : Q.Holds o S tag e j)
    (he : e ≤ a) (hj : j ≤ a) : Q.Holds o S tag a a := by
  obtain ⟨q,hq,hq',E₀,h₀,r',s',g,M,hM⟩ := h
  refine ⟨q,hq,hq'.trans (Nat.pow_le_pow_right (by decide) he),E₀,h₀,r',s',g,
    ⟨M.Z,M.Y,M.U,M.P,M.Q,M.E,M.hz.mono hj,M.hy.mono hj,?_,M.residue,M.value⟩,hM⟩
  intro s t h' i
  exact (M.bounded s t h' i).trans (pow_le_pow_right₀ (by norm_num) hj)

def Uniform (j : ℕ) :=
  ∀ C : ℕ, (2^j)^7 ≤ C →
    ∃ T : Joint.Chart.Data u (2^N) C Q.visible.X, ∃ S,
      eps j ≤ pr S ∧ (∀ z, S z → Y.Domain z) ∧
      Q.Holds 2 S T.coarse j j ∧ Q.Holds 0 S T.coarse j j ∧ Q.Holds 1 S T.coarse j j

set_option maxHeartbeats 1500000 in
theorem uniform (R : Sequence H u) {j : ℕ} (h : Q.Shared R)
    (hC : N+R.cut ≤ j) (hd : R.third.output ≤ j)
    (h₀ : R.first.scale ≤ j) (h₁ : R.second.scale ≤ j) (h₂ : R.third.scale ≤ j)
    (j₀ : R.first.width l₀ ≤ j) (j₁ : R.second.width l₀ ≤ j) (j₂ : R.third.width l₀ ≤ j) :
    Q.Uniform j := by
  intro C hc
  obtain ⟨T,S,hp,hs,e₀,e₁,e₂⟩ := h C
    ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hC) 7).trans hc)
  exact ⟨T,S,(eps_le hd).trans hp,hs,e₀.up Q h₀ j₀,e₁.up Q h₁ j₁,e₂.up Q h₂ j₂⟩

#print axioms uniform
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
