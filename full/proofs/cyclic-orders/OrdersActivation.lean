import OrdersActivationKernel

/-! A finite discrepancy bound from the row identities. The
hypotheses on a presentation apply to every summand and do not
involve the diameter or height of the ambient group. -/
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
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (bits)

set_option maxHeartbeats 800000 in
theorem discrepancy_bound (hd : d ≤ g) {q : ℕ}
    (hq : let R := error H A J t b g;
          let L := Symbol.radiusCost d g H + (R+R+R);
          L+L+Z.chosen.d*radius (g+(H+1)+1) k H ≤ 2^q) :
    ∃ T : Finset ℝ, T.card ≤ 2^(3*bits J K t b+(q+2)*Z.chosen.d) ∧
      ∀ y, Symbol.discrepancy Y d y → y ∈ T := by
  obtain ⟨T,hT,hs⟩ := Y.count (fun y : Subtype (Symbol.discrepancy Y d) => y.val)
    (Symbol.radiusCost d g H) q (fun y => Symbol.in_groups y.property hd) hq
  exact ⟨T,hT,fun y hy => hs ⟨y,hy⟩⟩

#print axioms discrepancy_bound
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
