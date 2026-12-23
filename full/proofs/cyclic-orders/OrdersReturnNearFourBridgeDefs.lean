import OrdersBracketNearFourSplitDefs
import OrdersDenomNearFourDefs

/-! The kernel observation gives two words in integer coordinates.
The bridge turns these into signed axis tests in all real coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Pointwise
variable {p r : ℕ} {I J V : Type} [AddCommGroup V]

def WordSplit [NeZero p] (n : ℕ) (T : ZMod p → V)
    (f : ZMod p → I) (g : ZMod p → J) (v : V) : Prop :=
  ∃ a b : Formal (ZMod p), a.Valid f ∧ b.Valid g ∧ a.length ≤ 2^n ∧ b.length ≤ 2^n ∧
    a.eval T + b.eval T = v

structure AxisFamily [NeZero p] (n : ℕ) (Y : ZMod p → Vec r) where
  m : ℕ
  size : m ≤ n
  M : Fin m → ℕ
  pos : ∀ i, 1 ≤ M i
  v : Fin m → Vec r
  D : ℕ
  dpos : 1 ≤ D
  bound : D ≤ 2^n
  s : ℕ
  Z : ZMod p → Vec s
  lift : Lifts n Z
  B : Vec s →ₗ[ℝ] Vec m
  tag : ZMod p → Fin (2^n)
  coeff : ∀ x y, tag x = tag y → ∃ l : Fin m → ℤ, (∀ i, (l i).natAbs ≤ M i) ∧
    (∀ i, (l i:ℝ) = B (Z x - Z y) i) ∧ D • (Y x - Y y) = ∑ i, l i • v i

def AnchorBridge : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, A ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p r l j : ℕ} [Fact (Nat.Prime p)] {Y : ZMod p → Vec r},
      Lifts (A*n) Y → l ≤ A*n → j ≤ A*n → ∀ G : GridSplit l j Y,
      ∀ S : Finset (Fin r → ℤ), S ⊆ Cube.values G.T →
      (Cube.values G.T).card ≤ 2^(A*n)*S.card →
    ∀ {Ω I J : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop), eps (A*n) ≤ pr E →
    ∀ (f : Fin 3 → Ω → ZMod p → I) (g : Fin 3 → Ω → ZMod p → J),
      (∀ i z, (Cube.values (f i z)).card ≤ 2^l) →
      (∀ i z, E z → ∀ v ∈ S-S, WordSplit (A*n) G.T (f i z) (g i z) v) →
      ∃ (F : AxisFamily (C*n) Y) (E' : Ω → Prop), (∀ z, E' z → E z) ∧ eps (C*n) ≤ pr E' ∧
      ∀ i z, E' z → ∀ a t, t ≤ F.M a → WordSplit (C*n) Y (f i z) (g i z) (t • F.v a)

end Cyclic.Orders.NearFour
end
