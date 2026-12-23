import OrdersNearFourDefs
import DenomExactBox
import CoordBase

/-! Real and residue readouts with the same coefficient list.
The scale in each position can be arbitrarily large. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r m p : ℕ}

abbrev Y (r : ℕ) := ℝ × Vec r

def read (U : Vec r) : Vec r →ₗ[ℝ] ℝ where
  toFun z := ∑ i, U i * z i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_left_comm]

def Period (U : Vec r) (z : Vec r) := read U z = 0 ∧ Coord.integral z

structure Gap (U : Vec r) (W : Submodule ℝ (Vec r)) (R : ℝ) : Prop where
  zero : ∀ w ∈ W, read U w = 0
  cover : ∀ w ∈ W, ∃ z, Period U z ∧ ‖w - z‖ ≤ r * R
  far : ∀ z, Period U z → ∀ w ∈ W, ‖z - w‖ ≤ R → z ∈ W

def Small (U : Vec r) (W : Submodule ℝ (Vec r)) (D : ℝ) (y : Y r) : Prop :=
  ∃ z : Vec r, ‖z‖ ≤ D ∧ read U z = y.1 ∧ ∃ w ∈ W, Coord.integral (z + w - y.2)

def Quad {H : Type} [AddCommGroup H] (S : H → Prop) (q : H × H × H) :=
  S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧ S (q.1 + q.2.1 - q.2.2)

def alt4 {H V : Type} [AddCommGroup H] [AddCommGroup V] (f : H → V) (q : H × H × H) :=
  f q.1 + f q.2.1 - f q.2.2 - f (q.1 + q.2.1 - q.2.2)

def MetricLift : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {r m : ℕ},
    r ≤ 2^(A*n) → m ≤ 2^(A*n) → ∀ (U : Vec r) (W : Submodule ℝ (Vec r)),
    Gap U W ((2:ℝ)^(A*n)) → ∀ (M : Fin m → ℕ), (∀ i, 1 ≤ M i) →
    ∀ (S : ZMod p → Prop) (F : ZMod p → Fin m → Y r),
      eps (A*n) ≤ Cube.pr (fun q => Quad S q ∧
        ∀ i, Small U W ((2:ℝ)^(A*n)/M i) (alt4 F q i)) →
      ∃ T : ZMod p → Prop, (∀ x, T x → S x) ∧ eps (C*n) ≤ Cube.pr T ∧
      ∃ D : ℕ, 1 ≤ D ∧ D ≤ 2^(C*n) ∧
      ∃ l : ℕ, ∃ Z : ZMod p → Vec l, Lifts (C*n) Z ∧
      ∃ (c : Fin m → Y r) (L : Vec l →ₗ[ℝ] (Fin m → Y r)), ∀ a, T a →
        ∀ i, Small U W ((2:ℝ)^(C*n)/M i) (D • F a i - (c i + L (Z a) i))

end Cyclic.Orders.NearFour.Slope
end
