import OrdersCoordExpRat
import OrdersNetworkHaarDefs
import SharpDenomGaugeReal

/-! Interfaces for connected rational factors. All kernel dimensions
are computed on the real Lie algebra, before taking lattice quotients. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
export Cyclic.Sharp (VecQ)
export Cyclic.Sharp.Vertical (realSpace realQ)
variable {d e a : ℕ}

/-- A rational polynomial group law in exponential coordinates. -/
structure LogGroup (d : ℕ) where
  step : ℕ
  w : Fin d → ℕ
  positive : ∀ i, 1 ≤ w i
  degree : ∀ i, w i ≤ step
  sorted : Monotone w
  mul : Vec d → Vec d → Vec d
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  line : ∀ (x : Vec d) (t u : ℝ), mul (t • x) (u • x) = (t+u) • x
  law : ∀ i, Cross w (w i) (fun x y => mul x y i - (x i + y i))

def LogGroup.level (G : LogGroup d) (n : ℕ) (x : Vec d) :=
  ∀ i, G.w i < n → x i = 0

structure Lat (G : LogGroup d) (L : Set (Vec d)) : Prop where
  mul : ∀ {x y}, x ∈ L → y ∈ L → G.mul x y ∈ L
  neg : ∀ {x}, x ∈ L → -x ∈ L
  zero : (0 : Vec d) ∈ L
  denom : ∃ q : ℕ, 0 < q ∧ ∀ x ∈ L, integral ((q:ℝ) • x)
  axes : ∀ i : Fin d, ∃ q : ℕ, 0 < q ∧ axis i (q:ℝ) ∈ L

def Model.logMul (G : Model d) (x y : Vec d) := G.log (G.mul (G.exp x) (G.exp y))

def Model.ideal (G : Model d) (W : Submodule ℚ (VecQ d)) :=
  ∀ x x' y y' : Vec d, x-x' ∈ realSpace W → y-y' ∈ realSpace W →
    G.logMul x y - G.logMul x' y' ∈ realSpace W

structure Model.Strict {G : Model d} {H : Model e} (π : G.Hom H) : Prop where
  cont : Continuous π.toFun
  onto : ∀ n x, H.level n x → ∃ y, G.level n y ∧ π.toFun y = x
  lattice : ∀ x, integral x → ∃ y, integral y ∧ π.toFun y = x

def Model.Factor (G : Model d) (W : Submodule ℚ (VecQ d)) :=
  ∃ (e : ℕ) (H : Model e), H.step = G.step ∧
    e = finrank ℚ (VecQ d ⧸ W) ∧ ∃ π : G.Hom H, Model.Strict π ∧
      ∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace W

namespace Model
variable (G : Model d)

abbrev Readout := C(G.Space,ℂ)

def productAt (f : Vertex a → G.Space → ℂ) (q : Vertex a → G.Space) :=
  ∏ w, Gowers.twist w.card (f w (q w))

def mixed (a : ℕ) (f : Vertex a → G.Space → ℂ) :=
  ∫ q, G.productAt f q ∂G.haarCubes a

def meanCube (a : ℕ) (f : G.Space → ℂ) :=
  G.mixed a (fun _ => f)

def invariantBy (W : Submodule ℚ (VecQ d)) (f : G.Space → ℂ) :=
  ∀ x : Vec d, G.log x ∈ realSpace W → ∀ y, f (G.leftAction x y) = f y

def pairing (f g : G.Space → ℂ) := ∫ x, f x * conj (g x) ∂G.haar

end Model
end Cyclic.Orders.Nil
end
