import OrdersLayersExactFourForm
import OrdersDescentExactFourDefs
import OrdersFibreExactFourKernelDefs

/-! Four guarded trilinear phases. Their mixed product has a literal
character increment estimate on every good shift, simultaneously
for every frequency in the measured packet. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Gowers
open Sharp (eps)
open scoped ComplexConjugate
set_option autoImplicit false
variable {p d n m r : ℕ}

def Guarded (n : ℕ) (g : ZMod p → ℂ) : Prop :=
  Bdd g ∧ ∃ d ≤ n, ∃ (u : ZMod p → Vec d) (w : ZMod p → ℂ) (T : Tri d),
    Stable ((2:ℝ)^n) u w ∧ ∀ x, g x = w x * e (T (u x) (u x) (u x))

def mixed (g : Fin 4 → ZMod p → ℂ) (h : ZMod p × ZMod p) (x : ZMod p) :=
  g 0 x * conj (g 1 (x+h.1)) * conj (g 2 (x+h.2)) * g 3 (x+h.1+h.2)

def Selected [NeZero p] (n : ℕ) (f : ZMod p → ℝ) (good : ZMod p → Prop) : Prop :=
  ∃ (g : Fin 4 → ZMod p → ℂ) (S : (ZMod p × ZMod p) × ZMod p → Prop)
    (P : (ZMod p × ZMod p) → ZMod p → Prop),
    (∀ i, Guarded n (g i)) ∧ eps n ≤ Cube.pr S ∧
    ∀ z, S z → eps n ≤ mass f z.1 (P z.1) ∧ ‖mixed g z.1 z.2‖ = 1 ∧
      ∀ ξ, P z.1 ξ → ∀ y, good y →
        ‖mixed g z.1 (z.2+y) - mixed g z.1 z.2 * chi ξ y‖ ≤ 1/10

def Turns (δ x : ℝ) := ∃ i : ℤ, |x - i| ≤ δ

def Vary (T : Form (Vec m)) (q : ℕ) (δ : ℝ) (small : Vec m → Prop)
    (l z₁ z₂ : Vec m) : Prop :=
  ∀ x, small x →
    Turns δ ((q:ℝ)*skew T l x z₁) ∧ Turns δ ((q:ℝ)*skew T l x z₂) ∧
    ∀ y, small y → Turns δ ((q:ℝ)*skew T l x y)

end Cyclic.Orders.NearFour.Exact.Cubic
end
