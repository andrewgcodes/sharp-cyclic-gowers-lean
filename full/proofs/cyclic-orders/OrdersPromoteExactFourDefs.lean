import OrdersNearFourDefs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Covering by translates with an integer bit budget. Tests are
arbitrary finite sets; all additivity is in the labels. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G]

def sums (n : ℕ) (U : Set G) : Set G := n • U

def deltas (f : I → G) (P : Finset I) : Set G :=
  {x | ∃ i ∈ P, ∃ j ∈ P, f i - f j = x}

def SymmZero (V : Set G) : Prop := 0 ∈ V ∧ ∀ x ∈ V, -x ∈ V

def HalvingCover (X V : Set G) (J : ℕ) : Prop :=
  ∃ U : Finset G, U.card ≤ 2^J ∧ ∀ x ∈ X, ∃ u ∈ U, x-u ∈ V

def Halving : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {L G I : Type} [AddCommGroup L] [AddCommGroup G] (S : Finset L) (P : Finset I),
    S.Nonempty → P.Nonempty → (S-S).card ≤ 2^(A*t^8)*S.card →
    ∀ (M : L →+ (I → G)) (V : Set G), SymmZero V →
    (∀ i ∈ S, HalvingCover (sums (2^(t^9)) (deltas (M i) P)) V (A*t^17)) →
    ∃ S' ⊆ S, ∃ P' ⊆ P, ∃ Z : Set G, SymmZero Z ∧
      S.card ≤ 2^(C*t^8)*S'.card ∧ P.card ≤ 2^(C*t^17)*P'.card ∧
      (∀ i ∈ S', deltas (M i) P' ⊆ Z) ∧
      HalvingCover (sums (2^(t^9)) Z) (sums (2^(C*t^9)) V) (C*t^17)

#print Halving
end Cyclic.Orders.NearFour.Exact
end
