import OrdersChartReading

/-! Combine the per-displacement readings with rectification in
the scaled product. The model is fixed across all retained rows. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Rectify (Within Long Admissible)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Cyclic.Orders.Joint.Plane (Both represents slant diff)
open Catalogue (Edge Pair Index rate)
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)
open Rectify (Sample base)
open Catalogue (narrow)

variable {α : ℝ} {M : ℕ}

def graphError (a M : ℕ) (R : ℝ) :=
  let e := Gradient.triple a R
  (M:ℝ)^3*(e+e)

def mult (a M : ℕ) := M^3*Gradient.three a

def size (a M : ℕ) := Gradient.height (mult a M)*a

def tolerance (r K a M : ℕ) (R : ℝ) :=
  let n := mult a M
  let e := graphError a M R
  let L := Gradient.price (Fin r) n e
  a*((r:ℝ)*((↑(2*(K^2)^10:ℕ):ℝ)*L))+Gradient.height n*R

def Enough (M a : ℕ) (R L : ℝ) :=
  let e := Gradient.triple a R
  (0 ≤ e) ∧ (M:ℝ)^4*(4*(e+e)) ≤ L ∧ 3*((M:ℝ)^3*(e+e)) ≤ L ∧
    Gradient.Enough L (mult a M) (graphError a M R) ∧
    0 ≤ graphError a M R

def success (B J M : ℕ) (ρ α : ℝ) :=
  let δ := 1/(1+J*rate B)
  let τ := (Gradient.three (B+1):ℝ)/M
  Counting.size (Index B J) * α + δ ≤
    (ρ - 2100*Catalogue.loss₃ (Index B J) δ τ)*(1/2)

end Data
end Cyclic.Orders.Joint.Chart
end
