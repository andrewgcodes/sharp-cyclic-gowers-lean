import OrdersClockCatalog
import OrdersClockBox120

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
namespace Board.Chosen
variable {p u h r l : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h} (Q : Chosen B r l)

abbrev Clocks120 (W : Submodule ℝ (Vec Q.d)) (k : ℕ) (a : ZMod p) :=
  Catalog Q.U W (2^(B.length+(l+1)+1+1)) (B.count*(B.n+1)) (B.b+B.n) k
    (fun j : Written p => Letter B.b B.refs.first.X j.1 j.2)
    (fun j b => ∀ t, Q.D (j.1 t,a,b))
    (fun j b => Q.C 2 b (Slots j.1 j.2 (fun y => B.refs.last.plane.hidden y a)))

set_option maxHeartbeats 1200000 in
theorem catalog120 {k d : ℕ} (hr : B.length+(B.bits+1)+1 ≤ r)
    (h₁ : k+4 ≤ B.length) (hp : 2^(k+1) ≤ p)
    (hk : d+(k+2) ≤ B.length) (hd : B.count*(B.n+1)+1 ≤ 2^d)
    {W : Submodule ℝ (Vec Q.d)} {R : ℝ} (hg : Gap Q.U W R)
    (hR : 3*((2:ℝ)^(B.length+(l+1)+1)+(2:ℝ)^d*(2:ℝ)^(B.length+(l+1)+1)) ≤ R)
    (a : ZMod p) : Nonempty (Q.Clocks120 W k a) := by
  apply catalog
  intro X inst j hw hS
  let x₀ := Classical.choice inst
  obtain ⟨b,hb⟩ := Cube.pr_exists ((eps_pos _).trans_le (hS x₀))
  exact Q.box120 ((j x₀).1 0,a,b) (hb 0) hr h₁ hp hk hd
    (fun i => (j i).1) (fun i => (j i).2) hw
    (fun i b => ∀ t, Q.D ((j i).1 t,a,b))
    hS (fun _ _ h => h) hg hR

#print axioms catalog120
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
