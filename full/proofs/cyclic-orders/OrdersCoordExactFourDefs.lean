import OrdersFibreExactFourDefs
import OrdersGowersExactFourDefs
import OrdersLayersExactFourDefs
import CoordBase

/-! The state only reads the active part of each projected lattice
point. No norm bound is required on the reconstruction or dual maps. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m r : ℕ}

def smallActive (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (W : ℝ) (l : Vec m) :=
  ∃ y : ZMod p, Bohr γ W y ∧ Bohr χ W y ∧ l = fun i => center (γ i*y)

structure Projection (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)
    (u q : ℕ) (B W : ℝ) (M : ℕ) where
  extra : (Vec m × Vec r) →ₗ[ℝ] Vec u
  R : Vec (m+u) →ₗ[ℝ] Vec q
  proj : (Vec m × Vec r) →ₗ[ℝ] Vec q
  act : Vec q →ₗ[ℝ] Vec m
  basis : Fin q → Vec q
  dual : Vec q →ₗ[ℝ] Vec q
  extra_integer : ∀ x, Coord.integral x.1 → Coord.integral x.2 → Coord.integral (extra x)
  extra_bound : ∀ x, ‖extra x‖ ≤ B * ‖x‖
  proj_bound : ∀ x, ‖proj x‖ ≤ B * ‖x‖
  act_bound : ∀ x, ‖act x‖ ≤ B * ‖x‖
  basis_bound : ∀ i, ‖basis i‖ ≤ B
  reconstruct : ∀ x, ∑ i, dual x i • basis i = x
  dual_basis : ∀ i j, dual (basis j) i = if i = j then 1 else 0
  small : ∀ y l v, Congruent γ y l → Congruent χ y v → ‖(l,v)‖ ≤ B⁻¹ →
    R (Fin.append l (extra (l,v))) = proj (l,v) ∧ act (proj (l,v)) = l ∧
    Coord.integral (dual (proj (l,v)))
  blocks : ∀ ω d, ‖ω‖ ≤ 4 → ‖d‖ ≤ 4 → Coord.integral (dual ω - d) →
    Cubic.Blocks (smallActive γ χ W) M (act (ω - ∑ i, d i • basis i))

def Project : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p m r : ℕ} [NeZero p], m ≤ A*t^8 → r ≤ A*t^10 →
      ∀ (γ : Fin m → ZMod p) (χ : Fin r → ZMod p), (∃ i, γ i = 1) →
      ∃ u ≤ C*t^8, ∃ q ≤ C*t^8,
        Nonempty (Projection γ χ u q ((2:ℝ)^(C*t^8)) (eps (A*t^8)) (2^(C*t^10)))

end Cyclic.Orders.NearFour.Exact
