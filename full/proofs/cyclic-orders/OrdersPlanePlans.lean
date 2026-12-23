import OrdersPlaneLayers

/-! A configuration of all six return problems, with all lifts
in one common stack. The fine cutoff can still be enlarged after
the projections and the restrictions are chosen. -/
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


open Board.Chosen.Clocks (probeCost)

structure Plan (u v P N r : ℕ) (L : ℝ) where
  visible : Y.Visible u
  coefficients : ∀ o, Y.Columns o r
  W : ∀ o, Submodule ℝ (Vec (coefficients o).list.d)
  gap : ∀ o, Gap (coefficients o).U (W o) L
  density : ∀ o, eps v ≤ pr (Y.domain o)
  chart : ∀ {C : ℕ}, (2^N)^7 ≤ C → Nonempty (Joint.Chart.Data u (2^N) C visible.X)
  fits : ∀ {C : ℕ}, (2^N)^7 ≤ C → ∀ T : Joint.Chart.Data u (2^N) C visible.X,
    ∀ o, (coefficients o).available N P v visible T (W o)

set_option maxHeartbeats 2000000 in
theorem prepare (A₀ : Y.Visible u)
    (hH : 2 ≤ H) (hc : w+2*n ≤ B*H) (hd : (B+7)*m+1 ≤ (2^H)^3)
    (hv : probeCost K t b ≤ v)
    (hn : v+1+2*u+10 ≤ P) (hP : 12307*P+2*u+10 ≤ N)
    (hw : 27*N+4 ≤ Z.board.b) (hk : 90*N ≤ k)
    (hL : 2^(3025*N+8*H+7) ≤ L) :
    Nonempty (Y.Plan u v P N ((B+7)*m) L) := by
  let V := fun o => Classical.choice (Y.columns o hH hc hd)
  choose W hW he using fun o => (V o).project A₀ hn hP hw hk hL
  refine ⟨⟨A₀,V,W,hW,fun o => (eps_le hv).trans (Y.domain_density o),?_,?_⟩⟩
  · intro C hC
    exact Joint.Chart.chart (Nat.le_self_pow (by omega) _) hC
      (Nat.pow_le_pow_right (by decide) (by omega)) A₀.lifts
  exact fun {_} hC T o => he o hC T

#print axioms prepare
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
