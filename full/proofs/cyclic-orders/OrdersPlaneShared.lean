import OrdersPlaneSequence

/-! All three passes use one ordinary lift stack and the same
coarse coordinates. There is one final restriction of the
original domain, in its original order. -/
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

def Shared (A : Sequence H u) :=
  ∀ C : ℕ, (2^(N+A.cut))^7 ≤ C →
    ∃ T : Joint.Chart.Data u (2^N) C Q.visible.X, ∃ S,
      eps A.third.output ≤ pr S ∧ Q.common T A.first A.second A.third S

set_option maxHeartbeats 2000000 in
theorem share (R : Sequence H u)
    (hr : r ≤ 2^u) (hl : R.bits ≤ l₀)
    (hd : probeCost K t b ≤ R.first.v)
    (hw : 27*(R.first.N+R.second.N+R.third.N)+4 ≤ Z.board.b)
    (hk : 90*(R.first.N+R.second.N+R.third.N) ≤ k)
    (ha : R.eligible p) : Q.Shared R := by
  intro C hc
  obtain ⟨T⟩ := Q.chart ((Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right N R.cut)) 7).trans hc)
  have h₁ : R.first.v ≤ R.second.v := by
    have h := R.continues
    unfold Stage.output at h
    omega
  have h₂ : R.second.v ≤ R.third.v := by
    have h := R.ends
    unfold Stage.output at h
    omega
  have he (M : Stage H u) (h₁ : R.first.v ≤ M.v) (h₂ : M.N ≤ R.first.N+R.second.N+R.third.N)
      (h₃ : M.bits ≤ R.bits) (h₄ : M.cut ≤ R.cut) (h₅ : M.LiftsAt p) :
      Allowed M p t b K Z.board.b k l₀ C :=
    ⟨hd.trans h₁,by omega,by omega,h₃.trans hl,
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega : M.cut ≤ N+R.cut)) 7).trans hc,h₅⟩
  have ha₀ := he R.first le_rfl (by omega) (by unfold Sequence.bits;omega)
    (by unfold Sequence.cut;omega) ha.1
  have ha₁ := he R.second h₁ (by omega) (by unfold Sequence.bits;omega)
    (by unfold Sequence.cut;omega) ha.2.1
  have ha₂ := he R.third (h₁.trans h₂) (by omega) (by unfold Sequence.bits;omega)
    (by unfold Sequence.cut;omega) ha.2.2
  obtain ⟨S,_,hp,h⟩ := Q.three _ _ _ hr ha₀ ha₁ ha₂ R.continues R.ends T Y.Domain
    (fun _ hz => hz) ((eps_le hd).trans Y.corners)
  exact ⟨T,S,hp,h⟩

#print axioms share
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
