import SharpBalanceDefs

/-! The horizontal obstruction in a first-layer difference test. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open MeasureTheory UnitAddTorus Finset Coord Vertical
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {d p : ℕ}

def EscapeStatement : Prop :=
  ∀ {d : ℕ} (B : LinearMap.BilinForm ℝ (Vec d)),
    (∀ x y, Coord.integral x → Coord.integral y → ∃ m : ℤ, B x y = m) →
    (∃ x y, B x y ≠ B y x) → ∀ ε : ℝ, 0 < ε →
    ∃ S : Finset (Z d), (∀ k ∈ S, k ≠ 0) ∧ ∀ (p : ℕ) [NeZero p] (a : Vec d),
      Coord.integral ((p:ℝ) • a) → (∀ k ∈ S, ¬∃ z : ℤ, pairing k a = z) →
      ∀ c b : ℝ, Cube.pr (fun h : ZMod p => ∃ z : ℤ,
        c + (h.val:ℝ)*b - B (fun i => Int.fract ((h.val:ℝ)*a i)) a -
          B a (fun i => (⌊(h.val:ℝ)*a i⌋:ℝ)) = z) ≤ ε

namespace Escape
def frac (a : Vec d) (u : ℝ) : Vec d := fun i => Int.fract (u*a i)
def whole (a : Vec d) (u : ℝ) : Vec d := fun i => (⌊u*a i⌋:ℝ)
def Obstruction (B : LinearMap.BilinForm ℝ (Vec d)) (a : Vec d) (c b u : ℝ) : Prop :=
  ∃ z : ℤ, c + u*b - B (frac a u) a - B a (whole a u) = z
end Escape
end Cyclic.Sharp.Balance
end
