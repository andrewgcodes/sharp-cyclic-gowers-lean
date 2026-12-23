import OrdersModelCube
import SharpControlWords

/-! A weighted polynomial group law in coordinates for which each
coordinate axis is a one-parameter subgroup. The chart sends ordered
coordinates to this original law. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d a n k : ℕ}

structure Raw (d : ℕ) where
  step : ℕ
  w : Fin d → ℕ
  positive : ∀ i, 1 ≤ w i
  degree : ∀ i, w i ≤ step
  sorted : Monotone w
  mul : Vec d → Vec d → Vec d
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  axis_add : ∀ i s t, mul (axis i s) (axis i t) = axis i (s+t)
  law : ∀ i, Cross w (w i) (fun x y => mul x y i - (x i + y i))
  mul_integral : ∀ {x y}, integral x → integral y → integral (mul x y)

namespace Raw
variable (R : Raw d)

def level (j : ℕ) (x : Vec d) : Prop := ∀ i, R.w i < j → x i = 0
def Agree (j : ℕ) (x y : Vec d) : Prop := ∀ i, R.w i < j → x i = y i

def Curve (g : ℤ → Vec d) : Prop :=
  ∀ i, curveGrading.deg (R.w i) (fun n => g n i)

def Cube (c : Vertex a → Vec d) : Prop :=
  ∀ i, BoolPoly (R.w i) (fun v => c v i)

def collect (x : Vec d) : ℕ → Vec d
  | 0 => 0
  | j+1 => if h : j < d then R.mul (collect x j) (axis ⟨j,h⟩ (x ⟨j,h⟩)) else collect x j

def encode (x : Vec d) := R.collect x d

def iterate (z : Vec d) : ℕ → Vec d
  | 0 => 0
  | j+1 => iterate z j + (z - R.encode (iterate z j))

def decode (z : Vec d) := R.iterate z R.step

def op (x y : Vec d) := R.decode (R.mul (R.encode x) (R.encode y))

def commAxis (i j : Fin d) (s t : ℝ) :=
  R.mul (R.mul (axis i s) (axis j t)) (R.mul (axis i (-s)) (axis j (-t)))

def UnitComm : Prop :=
  ∀ i j : Fin d, (∀ s t, R.commAxis i j s t = 0) ∨
    (∃ k, ∀ s t, R.commAxis i j s t = axis k (s*t)) ∨
    (∃ k, ∀ s t, R.commAxis i j s t = axis k (-(s*t)))

end Raw
end Cyclic.Orders.Nil
end
