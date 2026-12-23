import OrdersNearFourDefs

/-! Input to the lattice recharting step. Only differences between
nearby retained labels are tested. The two test conditions hold on
the full product of the retained projections. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

def LocalIntegral (m : ℕ) (S : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (B : BiAffine r s) : Prop :=
  (∀ a a' x, (∃ y, S (a,y)) → (∃ y, S (a',y)) → (∃ b, S (b,x)) →
    ‖Z a - Z a'‖ ≤ eps m →
    ∃ z : ℤ, B.eval (Z a) (Y x) - B.eval (Z a') (Y x) = z) ∧
  (∀ a x x', (∃ y, S (a,y)) → (∃ b, S (b,x)) → (∃ b, S (b,x')) →
    ‖Y x - Y x'‖ ≤ eps m →
    ∃ z : ℤ, B.eval (Z a) (Y x) - B.eval (Z a) (Y x') = z)

def Ready (A t : ℕ) (S : ZMod p × ZMod p → Prop)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d) : Prop :=
  ∃ T : Finset (Fin d → ℤ), 2^(t^9*d) ≤ 2^(A*t^17)*T.card ∧
    (∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^(t^9+1)) ∧
    ∀ v ∈ T, ∃ B L : BiAffine r s, LocalIntegral (A*t^9) S Z Y B ∧
      ∀ a x, S (a,x) →
        |L.eval (Z a) (Y x)| ≤ (2:ℝ)^(A*t^9) ∧
        ∃ z : ℤ, (∑ i, (v i:ℝ)*f a x i) - B.eval (Z a) (Y x) - L.eval (Z a) (Y x) = z

#print Ready
end Cyclic.Orders.NearFour.Exact
end
