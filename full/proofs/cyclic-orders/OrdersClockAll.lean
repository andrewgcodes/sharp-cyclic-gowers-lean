import OrdersClockCatalog012
import OrdersClockCatalog021
import OrdersClockCatalog102
import OrdersClockCatalog120
import OrdersClockCatalog201
import OrdersClockCatalog210

/-! The same quotient and the same subspace work for every
anchor and all six orders of the three coordinates. -/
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

structure Clocks (W : Submodule ℝ (Vec Q.d)) (k : ℕ) where
  at012 : ∀ a, Q.Clocks012 W k a
  at021 : ∀ a, Q.Clocks021 W k a
  at102 : ∀ a, Q.Clocks102 W k a
  at120 : ∀ a, Q.Clocks120 W k a
  at201 : ∀ a, Q.Clocks201 W k a
  at210 : ∀ a, Q.Clocks210 W k a

set_option maxHeartbeats 1200000 in
theorem clocks {k d : ℕ} (hr : B.length+(B.bits+1)+1 ≤ r)
    (h₁ : k+4 ≤ B.length) (hp : 2^(k+1) ≤ p)
    (hk : d+(k+2) ≤ B.length) (hd : B.count*(B.n+1)+1 ≤ 2^d)
    {R : ℝ} (hR : 3*((2:ℝ)^(B.length+(l+1)+1)+(2:ℝ)^d*(2:ℝ)^(B.length+(l+1)+1)) ≤ R) :
    ∃ W, Gap Q.U W R ∧ Nonempty (Q.Clocks W k) := by
  have h₀ : 0 ≤ R := le_trans (by positivity) hR
  obtain ⟨W,hg⟩ := Drift.exists_gap Q.U R h₀
  exact ⟨W,hg,⟨⟨fun a => Classical.choice (Q.catalog012 hr h₁ hp hk hd hg hR a),
    fun a => Classical.choice (Q.catalog021 hr h₁ hp hk hd hg hR a),
    fun a => Classical.choice (Q.catalog102 hr h₁ hp hk hd hg hR a),
    fun a => Classical.choice (Q.catalog120 hr h₁ hp hk hd hg hR a),
    fun a => Classical.choice (Q.catalog201 hr h₁ hp hk hd hg hR a),
    fun a => Classical.choice (Q.catalog210 hr h₁ hp hk hd hg hR a)⟩⟩⟩

#print axioms clocks
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
