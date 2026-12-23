import OrdersChartLinked

/-! Apply the common coefficient theorem inside the plan built
from the true fifth-norm derivative graph. The saved completion
bound persists on the pair set obtained by the comparison. -/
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
variable {Y} (Q : Y.Plan u v P N r L)

def error (P N H : ℕ) := 12305*P + 12305*N + (12353*N+8*H+10)

set_option maxHeartbeats 2400000 in
theorem compare (o : Fin 6) (S : Point (ZMod p) → Prop)
    (hS : ∀ z, S z → Y.domain o z) (hρ : eps v ≤ pr S)
    (hs : 2*(12307*N+4*u)+3 ≤ s)
    (hl : 2^(2000000*s+error P N H+100) ≤ L)
    (hC : (2^N)^7 ≤ C) (hs' : (Joint.Chart.Data.laterBase s)^7 ≤ C)
    (T : Joint.Chart.Data u (2^N) C Q.visible.X) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*P+12305*N) ∧
    ∃ T' : Joint.Chart.Data u (Joint.Chart.Data.laterBase s) C Q.visible.X,
    T'.fine = T.fine ∧ T'.coarse = T.coarse ∧
      Joint.Chart.Data.Compared (step (Q.coefficients o).U (Q.W o))
        (error P N H) (12307*N) s
        (fun x y => q • (Q.coefficients o).measured (Q.W o) x y)
        Q.visible.X T' (fun z => Joint.Plane.has S (v+1) z.1 z.2) := by
  obtain ⟨q,hq,hq',E₁,he,hp,hfit⟩ := Q.fits hC T o S hS hρ
  obtain ⟨hgap⟩ := Rectify.from_gap (Q.gap o)
  obtain ⟨T',h₁,h₂,E₂,ht,h'⟩ := T.linked Q.visible.lifts Q.visible.stable hs' hs
    hfit hp Drift.roots hgap hl
  exact ⟨q,hq,hq',T',h₁,h₂,E₂,fun z hz => he _ _ (ht _ hz),h'⟩

#print axioms compare
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
