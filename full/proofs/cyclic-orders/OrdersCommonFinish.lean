import OrdersClockAnchorsDefs

/-! Dispatch the final reference constraints for fixed normalized
parameters, after the last six cuts have been taken. -/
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

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)

namespace Return
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
  {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
  (Z : Return H m n l w g x j D F)

set_option maxHeartbeats 400000 in
theorem finish_anchor {V : Submodule ℝ (Vec Z.chosen.d)}
    (hg : Gap Z.chosen.U V (radius (g+(H+1)+1) k H))
    (X : Z.chosen.Clocks V k) (P : Point (ZMod p) → Prop)
    (hp : 2^(probeCost K t b+1) ≤ p)
    (hP : ∀ z, P z → Z.chosen.D z) (he : eps (K*t^b) ≤ pr P)
    (hY : ∀ i, Pilot.Fits (X.tasks i) A J K t b P)
    (hA : A*t^b ≤ g) :
    Nonempty (Z.Anchored k A J K t b) := by
  obtain ⟨Y⟩ := X.combine hY
  have hl : A*t^b + Z.board.bits ≤ Z.rate := by
    have H₁ := Z.limit
    rw [Z.relations] at H₁
    exact (Nat.add_le_add hA (Nat.le_succ _)).trans ((Nat.le_succ _).trans H₁)
  have h0 : 0 ≤ localError g H := pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) _
  obtain ⟨a,c,hc',ha,hc₀,hnet⟩ := Y.relations hP he hp (localError g H) h0 hl
  exact ⟨⟨V,hg,X,P,hP,he,Y,a,c,hc',ha,hc₀,fun i => (hnet i).1,fun i => (hnet i).2⟩⟩

#print axioms finish_anchor
end Return
end Cyclic.Orders.Joint.Response
end
