import OrdersDenomExactFourDefs
import OrdersBracketExactFourDefs
import OrdersNearFourDefs

/-! Arithmetic comparison at actual close pairs of retained lifts.
The estimates are uniform in the number of simultaneous tests. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical
set_option autoImplicit false

def PreResolve : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {r s d : ℕ} (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d),
      Normal A t D Z Y Q f →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*t^8) ≤ pr S ∧
      ∃ r' s' : ℕ, ∃ (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
        Lifts (C*t^8) Z' ∧ Lifts (C*t^8) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
        Ready C t S Z' Y' f

namespace Axis
variable {I : Type} {p r s r' s' : ℕ}

abbrev Domain (p : ℕ) := ZMod p × ZMod p → Prop

def L (D : Domain p) (a : ZMod p) := ∃ x, D (a,x)
def R (D : Domain p) (x : ZMod p) := ∃ a, D (a,x)

def Whole (x : ℝ) := ∃ m : ℤ, x = (m : ℝ)

def Rank (n : ℕ) (E : ZMod p → Prop) (g : ZMod p → I → ℝ) :=
  ∃ d ≤ n, ∃ U : Vec d →ₗ[ℝ] (I → ℝ), ∃ c : I → ℝ, ∀ x, E x → ∃ z, g x = c + U z

def Refines (Z : ZMod p → Vec r) (Z' : ZMod p → Vec r') :=
  Extends Z Z' ∧ ∀ a b, ‖Z a - Z b‖ ≤ ‖Z' a - Z' b‖

def value (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : I → BiAffine r s) (a x : ZMod p) (i : I) := (Q i).eval (Z a) (Y x)

structure Input (A t : ℕ) [NeZero p] (D : Domain p) (Z : ZMod p → Vec r)
    (Y : ZMod p → Vec s) (Q : I → BiAffine r s) (f : ZMod p → ZMod p → I → ℝ) : Prop where
  density : eps (A*t^8) ≤ pr D
  left : Lifts (A*t^8) Z
  right : Lifts (A*t^8) Y
  linear : Freiman (L D) Z
  ranks : ∀ a, Rank (A*t^8) (fun x => D (a,x)) (f a)
  bound : ∀ a x, D (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^9)
  congr : ∀ a x, D (a,x) → ∀ i, Whole (f a x i - value Z Y Q a x i)

def Vertical (n : ℕ) (D : Domain p) (Y : ZMod p → Vec s)
    (f : ZMod p → ZMod p → I → ℝ) (P : Finset I) :=
  ∀ a, L D a → ∀ x x', R D x → R D x' → ‖Y x-Y x'‖ ≤ eps n →
    ∀ i ∈ P, Whole (f a x i - f a x' i)

structure Output (C t : ℕ) [NeZero p] (D : Domain p) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : I → BiAffine r s) (P : Finset I) (D' : Domain p) (Z' : ZMod p → Vec r')
    (Y' : ZMod p → Vec s') (P' : Finset I) (i₀ : I) (B U : I → BiAffine r' s') : Prop where
  subset : ∀ a, D' a → D a
  density : eps (C*t^8) ≤ pr D'
  left : Lifts (C*t^8) Z'
  right : Lifts (C*t^8) Y'
  l_ext : Refines Z Z'
  r_ext : Refines Y Y'
  linear : Freiman (R D') Y'
  subtests : P' ⊆ P
  pivot : i₀ ∈ P'
  count : P.card ≤ 2^(C*t^17) * P'.card
  equation : ∀ a x i, value Z' Y' B a x i =
    (value Z Y Q a x i - value Z Y Q a x i₀) - value Z' Y' U a x i
  bound : ∀ a, L D' a → ∀ x i, |value Z' Y' U a x i| ≤ (2:ℝ)^(C*t^9)
  vertical : Vertical (C*t^9) D' Y' (value Z' Y' B) P'
  same : ∀ a a', L D' a → L D' a' →
    (∀ x, R D x → ∀ i ∈ P, Whole (value Z Y Q a x i - value Z Y Q a' x i)) →
    ∀ x i, value Z' Y' U a x i = value Z' Y' U a' x i

def Step : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {I : Type} [Fintype I] {r s : ℕ}
    (D : Domain p) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
    (Q : I → BiAffine r s) (f : ZMod p → ZMod p → I → ℝ) (P : Finset I),
    P.Nonempty → Input A t D Z Y Q f →
    ∃ (r' s' : ℕ) (D' : Domain p) (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s')
      (P' : Finset I) (i₀ : I) (B U : I → BiAffine r' s'), Output C t D Z Y Q P D' Z' Y' P' i₀ B U

end Axis
end Cyclic.Orders.NearFour.Exact
end
