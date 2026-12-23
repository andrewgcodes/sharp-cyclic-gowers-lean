import OrdersModelCube
import SharpDefs

/-!
# Inputs for the all-orders transfer

The prime orbit readouts are fixed at each dyadic scale, before the
prime and the signal are chosen. The ambient embedding may change the
Lipschitz bound by any finite amount depending on the source model.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Transfer
open Cyclic.Sharp (eps)
open scoped BigOperators ComplexConjugate
set_option autoImplicit false

structure Source where
  d : ℕ
  G : Model d
  F : Vec d → ℂ

def Source.Good (T : Source) (s D : ℕ) : Prop :=
  T.d ≤ D ∧ T.G.step = s-1 ∧ ∃ L : ℝ, 0 ≤ L ∧ T.G.Decoder 1 L T.F

def FinitePrime (s : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ (S : Finset Source) (P : ℕ),
    (∀ T ∈ S, T.Good s (C*n^C)) ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → eps n ≤ Gowers.U s f →
          ∃ T ∈ S, ∃ u : ZMod p → Vec T.d, T.G.Polynomial u ∧
            eps (C*n) ≤ ‖𝔼 x, f x * conj (T.F (u x))‖

def UnitEmbed : Prop :=
  ∀ {d : ℕ} (G : Model d), ∃ (e : ℕ) (J : Model e), J.step = G.step ∧
    e ≤ ((d+1)^G.step)^2 ∧ J.Rationality 1 ∧ J.PresentationHeight 1 ∧
    ∃ π : G.Hom J, ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧
      ∀ F, G.Decoder 1 L F → ∃ A, J.Decoder 1 B A ∧ ∀ x, A (π.toFun x) = F x

/-- The function includes complex conjugation, as required to plug
directly into the finite transfer's non-conjugated correlation. -/
def Periodic {N : ℕ} [NeZero N] (s D : ℕ) (L : ℝ) (g : ZMod N → ℂ) : Prop :=
  ∃ d ≤ D, ∃ G : Model d, G.step = s-1 ∧ G.Rationality 1 ∧ G.PresentationHeight 1 ∧
    ∃ u, G.Linear N u ∧ ∃ F, G.Decoder 1 L F ∧ ∀ x, conj (F (G.orbit u x)) = g x

end Cyclic.Orders.Nil.Transfer
