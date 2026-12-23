import OrdersPlanePlans
import OrdersCommonFifth

/-! Set the ordinary scale before word lengths and the retained
density exponent before the recurrence margin. -/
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

open Scale (room horizon)
open Gowers
open Gowers.Glue (unit)
namespace Budget
variable {C K L U N P H t b v W B k : ℕ}

def stack (C L K : ℕ) := 6*(C+C+L+1+K)

theorem stack_le {p : ℕ} [Fact (Nat.Prime p)] {m w g x j : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (Z : Return (t^b) m (C*t^b) (L*t^b) w g x j D F)
    (hH : 1 ≤ t^b) : Return.Anchored.testCost Z K t b ≤ stack C L K * t^b := by
  rw [Return.Anchored.testCost,Z.ordinary,Z.reference,stack,mul_assoc 6]
  simp only [add_mul,one_mul]
  omega

theorem stack_pos (C L K : ℕ) : 1 ≤ stack C L K := by unfold stack;omega

theorem costs (hH : 2 ≤ H) (h₁ : v+2*U+12 ≤ P) (h₂ : 12307*P+2*U+12 ≤ N)
    (h₃ : 27*N+4 ≤ W) (h₄ : 90*N ≤ k) (h₅ : W+2*C ≤ B) :
    v*H+1+2*(U*H)+10 ≤ P*H ∧ 12307*(P*H)+2*(U*H)+10 ≤ N*H ∧
    27*(N*H)+4 ≤ W*H ∧ 90*(N*H) ≤ k*H ∧ W*H+2*(C*H) ≤ B*H := by
  have e₁ := Nat.mul_le_mul_right H h₁
  have e₂ := Nat.mul_le_mul_right H h₂
  have e₃ := Nat.mul_le_mul_right H h₃
  have e₄ := Nat.mul_le_mul_right H h₄
  have e₅ := Nat.mul_le_mul_right H h₅
  simp only [add_mul,mul_assoc] at e₁ e₂ e₃ e₄ e₅
  omega

lemma rank (b : ℕ) (hb : 1 ≤ b) (C B : ℕ) :
    ∃ n, ∀ t ≥ n, (B+7)*(C*t^(b+1))+1 ≤ (2^(t^b))^3 := by
  obtain ⟨n,h⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small ((B+7)*C) (b+1))
  refine ⟨max 2 n,?_⟩
  intro t ht
  have hh := (h t (le_of_max_le_right ht)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_self_pow (Nat.ne_of_gt hb) t))
  rw [mul_assoc] at hh
  have ht₂ : 2 ≤ t := le_of_max_le_left ht
  have h₂ : 2 ≤ 2^(t^b) := Nat.le_self_pow (pow_ne_zero _ (by omega)) _
  have he := Nat.mul_le_mul_left (2^(t^b)) h₂
  have hp := Nat.pow_le_pow_right (by omega : 0 < 2^(t^b)) (by decide : 2 ≤ 3)
  rw [sq] at hp
  omega

#print axioms costs
#print axioms rank
end Budget
end Cyclic.Orders.Joint.Response
end
