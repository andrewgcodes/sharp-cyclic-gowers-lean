import OrdersCrossingCriterion

/-! Only the orders through the desired conclusion require
new input. At each one the same sparse comparison and common
orbit hypotheses suffice, with all lower orders available. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}


def Supplies (d : ℕ) : Prop :=
  ∃ b, 3 ≤ b ∧ Supply d b

theorem supplies_of_all {A C : ℕ}
    (h : ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → OffersAt d A C n p) : Supplies d := by
  refine ⟨3,le_rfl,A,C,0,?_⟩
  intro t ht _
  exact h (t^3) (ht.trans (by
    simpa using Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 1 ≤ 3)))

theorem Supplies.signal (h : Supplies d) : Signal d := by
  obtain ⟨b,hb,hs⟩ := h
  exact hs.scaled.signal hb

theorem combined_of_supply {s : ℕ} (hs : 2 ≤ s)
    (h : ∀ j, 2 ≤ j → j+3 ≤ s → Lower j → Supplies j) :
    Goal.Combined s :=
  Through.combined (fun j hj hu prev => (h j hj hu prev).signal) hs

theorem simultaneous_of_supply {s : ℕ} (hs : 2 ≤ s)
    (h : ∀ j, 2 ≤ j → j+3 ≤ s → Lower j → Supplies j) :
    Simultaneous s :=
  (simultaneous_iff s).mpr (combined_of_supply hs h)

#print axioms supplies_of_all
#print axioms Supplies.signal
#print axioms combined_of_supply
#print axioms simultaneous_of_supply

end Cyclic.Orders.Joint.Crossing
end
