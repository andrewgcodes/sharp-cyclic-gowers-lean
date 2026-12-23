import OrdersGowersExactFourDefs
import OrdersControlExactFourDefs
import OrdersLayersExactFourDefs
import OrdersFibreExactFourDefs

/-! Guarded lifts for four corners of a measured derivative. The same
linear readout applies to every choice of chart. Each corner can
choose a separate label, with uniform positive probability. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
set_option autoImplicit false
variable {p m r d : ℕ}

abbrev State (m : ℕ) := Vec m × Vec m

def Hit (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (n : ℕ)
    (R : Vec d →ₗ[ℝ] State m) (u : ZMod p → Vec d) (w : ZMod p → ℂ)
    (x : ZMod p) (X : State m) : Prop :=
  w x = 1 ∧ R (u x) = X ∧
    ∀ y : ZMod p, Bohr γ (eps n) y → Bohr χ (eps n) y →
      w (x+y) = 1 ∧ R (u (x+y)) = X + ((fun i => center (γ i*y)),(fun i => center (γ i*y)))

structure Charts [NeZero p] (n M : ℕ)
    (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (Z : ZMod p → Vec m)
    (small : Vec m → Prop) where
  d : ℕ
  size : d ≤ n
  I : Type
  finite : Fintype I
  inhabited : Nonempty I
  R : Vec d →ₗ[ℝ] State m
  u : I → ZMod p → Vec d
  w : I → ZMod p → ℂ
  stable : ∀ i, Stable ((2:ℝ)^n) (u i) (w i)
  base : ZMod p → State m
  ray : ZMod p → ZMod p → State m
  ray_fst : ∀ s h, (ray s h).1 = edge Z s h
  blocks : ∀ s h, Cubic.Blocks small M (ray s h).2
  hit : ∀ x, eps n ≤ Cube.pr (fun i => Hit γ χ n R (u i) (w i) x (base x))
  hit_one : ∀ x s h, eps n ≤ Cube.pr
    (fun i => Hit γ χ n R (u i) (w i) (x+h) (base x + ray s h))
  hit_two : ∀ x s h t k, eps n ≤ Cube.pr
    (fun i => Hit γ χ n R (u i) (w i) (x+h+k) (base x + ray s h + ray t k))

attribute [instance] Charts.finite Charts.inhabited

end Cyclic.Orders.NearFour.Exact
end
