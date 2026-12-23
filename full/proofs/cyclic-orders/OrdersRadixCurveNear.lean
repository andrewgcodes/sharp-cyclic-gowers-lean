import OrdersRadixFamilyCurve

/-! The same tolerance works for every bounded integer sample.
The two real triples at that sample may differ from their centered
representatives by unrelated integer vectors. -/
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
open ArrayLift (array_curve Uniform layerCost chainRate)
variable {m A L K : ℕ} {t : ℤ × Sample m → Vec 3} {F : PairFamily p U C n axis}
variable {u : Sample m} {x y : ℤ} {s s' : Point (ZMod p)}


def CurveNear (R : FamilyCurve F A t) (L : ℕ) (x y : ℤ) :=
  ∀ i l, (R i l).model.dist ((R i l).path x) ((R i l).path y) ≤
    eps ((chainRate 3 (C+A) + L)*n)

lemma cancel_scale (b L n : ℕ) :
    (2:ℝ)^(b*n) * eps ((b+L)*n) = eps (L*n) := by
  rw [add_mul]
  unfold eps
  rw [pow_add]
  field_simp

theorem near_of_curve {R : FamilyCurve F A t} (h : CurveNear R L x y)
    (hu : Nil.integral u) (hb : ∀ i, |u i| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t (x,u) - tripleCenter s))
    (hs' : Nil.integral (t (y,u) - tripleCenter s')) :
    F.Near (eps (L*n)) s s' := by
  intro i l
  rw [(F.model i l).dist_congr (F.wrap i l s _ hs) (F.wrap i l s' _ hs')]
  refine ((R i l).controls u hu hb x y).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (h i l) (by positivity)).trans_eq
    (cancel_scale (chainRate 3 (C+A)) L n)

#print axioms cancel_scale
#print axioms near_of_curve

end Cyclic.Orders.Joint.Radix
end
