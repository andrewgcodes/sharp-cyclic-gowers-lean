import OrdersBracketExactFourDefs
import OrdersDenomExactFourDefs

/-! The same test set and the same retained pair set survive conversion
of the two local integral conditions into one bounded correction. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

def Rechart : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {r s d : ℕ} (S : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d), d ≤ A*t^9 →
      eps (A*t^8) ≤ Cube.pr S → Lifts (A*t^8) Z → Lifts (A*t^8) Y →
      (∀ a x, S (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^9)) → Ready A t S Z Y f →
      ∃ r' s' : ℕ, ∃ (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
        Lifts (C*t^8) Z' ∧ Lifts (C*t^8) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
        Resolved C t S Z' Y' f
#print Rechart
end Cyclic.Orders.NearFour.Exact
end
