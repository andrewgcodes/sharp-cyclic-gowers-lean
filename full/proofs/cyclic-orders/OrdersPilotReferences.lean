import OrdersPilotPair

/-! After the six restrictions choose two actual references
per coordinate. A later relation chosen by using those probes
is covered whenever its observation satisfies the same bound. -/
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

open Cyclic.Orders.Joint.Probe (loss Detects Handles allCorners)
namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} {X : Q.Clocks W k}
  {A J K t b : ℕ} {E : Point (ZMod p) → Prop}

def probeCost (K t b : ℕ) := loss (loss (loss (K*t^b)))

theorem Both.references (Y : X.Both A J K t b E) (he : eps (K*t^b) ≤ pr E)
    (hp : 2^(probeCost K t b+1) ≤ p) (D : ℝ) (hD : 0 ≤ D) :
    ∃ a c : Point (ZMod p), eps (probeCost K t b) ≤ pr (allCorners E a c) ∧
      ∀ i, label i c - label i a ≠ 0 ∧
        Handles (Y.S i) (A*t^b) D (J*t^(b+1)+J*t^(b+1))
          (J*t^(2*b+1)+J*t^(2*b+1)+(probeCost K t b+1)) (label i c - label i a) :=
  Probe.references Y.S Y.controlled hD he hp

#print axioms Both.references
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
