import OrdersReturnNearFourWord
import DenomExactBox

/-! Word tests. The density and tag budget is separate from the late
choice of the length tested and the cost of the hidden lists. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false

open Denom.Exact (IBox)
variable {p r : ℕ} [NeZero p]

structure Palette (n : ℕ) (F : ZMod p → ZMod p → ℝ) where
  reg : ∀ a, Regular n (F a)
  P : Fin (2^n) → ZMod p → ℝ
  regular : ∀ i, Regular n (P i)
  key : ZMod p → ZMod p → Fin (2^n)
  small : ∀ a b, (Cube.values (F a + F b - F (a+b) - P (key a b))).card ≤ 2^n

structure Private (n : ℕ) (F : ZMod p → ZMod p → ℝ) where
  Z : ZMod p → ZMod p → Vec n
  U : ZMod p → Vec n →ₗ[ℝ] ℝ
  tag : ZMod p → ZMod p → ℝ
  lifts : ∀ a, Lifts n (Z a)
  small : ∀ a, (Cube.values (tag a)).card ≤ 2^n
  formula : ∀ a x, F a x = U a (Z a x) + tag a x

structure FirstTest (n l e d : ℕ) (F : ZMod p → ZMod p → ℝ) (Y : ZMod p → Vec r) where
  S : ZMod p → Prop
  pop : eps n ≤ pr S
  tag : ZMod p → ZMod p → Fin (2^n)
  clock : ∀ w : Formal (ZMod p), w.eval Y = 0 → w.eval id = 0
  U : Fin d → ℝ
  test : ∀ a, S a → ∀ w : Formal (ZMod p), w.Valid (tag a) →
    w.length ≤ 2^l → w.eval Y = 0 → IBox e U (w.eval (F a))

structure TripleTest (n l e d : ℕ) (F : ZMod p → ZMod p → ℝ) (Y : ZMod p → Vec r) where
  E : ZMod p × ZMod p × ZMod p → Prop
  pop : eps n ≤ pr E
  tag₁ : ZMod p → ZMod p → Fin (2^n)
  tag₂ : ZMod p → ZMod p → Fin (2^n)
  tag₃ : ZMod p → ZMod p → Fin (2^n)
  N : ZMod p → ZMod p → ℝ
  U : ZMod p → Fin d → ℝ
  test : ∀ a b c, E (a,b,c) → ∀ i j k w : Formal (ZMod p),
    i.Valid (tag₁ a) → j.Valid (tag₂ b) → k.Valid (tag₃ c) →
    i.length ≤ 2^l → j.length ≤ 2^l → k.length ≤ 2^l → w.length ≤ 2^l →
    i.eval Y = w.eval Y → j.eval Y = w.eval Y → k.eval Y = w.eval Y →
    IBox e (U (a+b+c)) (i.eval (F a) + j.eval (F b) + k.eval (F c) - w.eval (N (a+b+c)))

def Triples (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧
    ∀ L D : ℕ, 1 ≤ L → 1 ≤ D → ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {r d n₁ n₂ : ℕ} {F : ZMod p → ZMod p → ℝ}
        {Y : ZMod p → Vec r},
        n₁ ≤ A*t^b → n₂ ≤ A*t^b → Palette n₁ F → Private n₂ F → d ≤ D*t^(b+1) →
        FirstTest (A*t^b) (2*(L*t^b)) (D*t^b) d F Y →
        ∃ k ≤ K*t^(b+1), Nonempty (TripleTest (C*t^b) (L*t^b) (K*t^b) k F Y)

end Cyclic.Orders.NearFour
end
