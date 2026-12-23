import OrdersUnitsNearFourHomDefs

/-! The zero-th visible slot is an independent clock. Candidate
positions and frequencies depend only on its tail and the hidden
coordinates. The final circle correction has controlled coefficients. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical Matrix
set_option autoImplicit false

namespace Gate
variable {r s : ℕ}

def tail (x : Vec (r+1)) : Vec r := fun i => x i.succ
def square (x : Vec r) : Fin r → Fin r → ℝ := fun i j => x i * x j
def col (x : Vec r) (y : Vec s) (v : Fin r → Fin r → ℝ) (h : ℝ) : Letter r s → ℝ
  | .base => 1
  | .x i => x i
  | .y j => y j
  | .pair i j => v i j
  | .last => h

def cost (r s : ℕ) (R : ℝ) : ℝ := (10*((r:ℝ)+s+1)*(R+1))^4
end Gate

open Gate

structure Gate (r s : ℕ) extends ShearHom (r+1) s where
  J : Vec r → Vec s
  α : Vec r → Vec s → ℝ
  E : Vec r → Vec s → ℝ
  J_integral : ∀ z, Nil.integral z → Nil.integral (J z)
  E_bound : ∀ R : ℝ, 1 ≤ R → ∀ z y, ‖z‖ ≤ R → ‖y‖ ≤ R → |E z y| ≤ cost r s R
  E_lip : ∀ R : ℝ, 1 ≤ R → ∀ z y z' y', ‖z‖ ≤ R → ‖y‖ ≤ R → ‖z'‖ ≤ R → ‖y'‖ ≤ R →
    |E z y - E z' y'| ≤ cost r s R * max ‖z-z'‖ ‖y-y'‖
  apply_base : ∀ u x y v h, (B u *ᵥ col x y v h) .base = 1
  apply_x : ∀ u x y v h i, (B u *ᵥ col x y v h) (.x i) = u i + x i
  apply_y : ∀ u x y v h j, (B u *ᵥ col x y v h) (.y j) =
    y j + J (tail (u+x)) j - J (tail x) j
  apply_pair : ∀ u x y v h i j, (B u *ᵥ col x y v h) (.pair i j) =
    v i j + u i*x j + u j*x i + u i*u j
  apply_last : ∀ u x y (h : ℝ), Nil.integral x → Nil.integral y → (∃ a : ℤ, h = a) →
    ∃ a : ℤ, let z := tail (u+x)
             let w := y + J z - J (tail x)
             (B u *ᵥ col x y (square x) h) .last - (u 0+x 0) * (α z w - E z w) = (a:ℝ)

end Cyclic.Orders.NearFour
end
