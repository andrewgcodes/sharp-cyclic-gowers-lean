import OrdersRadixAddPair

/-! The family records only the models and their maps on three real
inputs. The auxiliary prime does not occur. Each factor compares
its assigned pair, with a single set of bounds for the whole family. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}


structure PairFamily (p U C n : ℕ) (axis : Fin r → Fin 3) where
  dim : Fin r → Fin (U*n) → ℕ
  model : ∀ i l, Model (dim i l)
  step : ∀ i l, (model i l).step = 3
  realized : ∀ i l, (model i l).Realized
  rationality : ∀ i l, (model i l).Rationality 1
  height : ∀ i l, (model i l).PresentationHeight 1
  integer : ∀ i l, IntegerLaw (model i l)
  signed : ∀ i l, SignedAxes (model i l)
  layers : ∀ i l, profile (model i l).w 3 C n
  point : ∀ i l, Vec 3 → Vec (dim i l)
  grade : ∀ {X : Type} (G : Nil.Grading X) (i l) (t : X → Vec 3),
    (∀ h, G.deg 1 (fun y => t y h)) →
    ∀ h, G.deg ((model i l).w h) (fun y => point i l (t y) h)
  zero : ∀ i l, point i l (tripleCenter (0 : Point (ZMod p))) = 0
  add : ∀ i l (s u : Point (ZMod p)) (t : Vec 3), Nil.integral (t-tripleCenter s) →
    (model i l).EquivMod (point i l (tripleCenter (s+u)))
      ((model i l).mul (point i l t) (point i l (tripleCenter u)))
  wrap : ∀ i l (s : Point (ZMod p)) (t : Vec 3), Nil.integral (t-tripleCenter s) →
    (model i l).EquivMod (point i l (tripleCenter s)) (point i l t)
  kernel : ∀ i l (s t : Point (ZMod p)),
    (model i l).EquivMod (point i l (tripleCenter s)) (point i l (tripleCenter t)) ↔
      pairProjection p (axis i) s = pairProjection p (axis i) t
  size : (∑ i, ∑ l, dim i l) ≤ r*U*C*n^3
  total : ∀ h, 1 ≤ h →
    (∑ i, ∑ l, Fintype.card (Layer (model i l).w h)) ≤ r*U*C*n^(4-h)
  above : ∀ h, 3 < h → (∑ i, ∑ l, Fintype.card (Layer (model i l).w h)) = 0

def PairFamily.Near (F : PairFamily p U C n axis) (δ : ℝ) (s t : Point (ZMod p)) :=
  ∀ i l, (F.model i l).dist (F.point i l (tripleCenter s)) (F.point i l (tripleCenter t)) ≤ δ

theorem PairFamily.joint (F : PairFamily p U C n axis) {m : ℕ}
    {t : ℤ × Sample m → Vec 3} (ht : JointFamily (fun _ => 1) t) (i l) :
    JointFamily (F.model i l).w (fun y => F.point i l (t y)) :=
  F.grade (jointGrading m) i l t ht

#print axioms PairFamily.joint

end Cyclic.Orders.Joint.Radix
end
