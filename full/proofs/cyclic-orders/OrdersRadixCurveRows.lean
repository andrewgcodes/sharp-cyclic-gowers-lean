import OrdersRadixCurveNear

/-! First select curves for the whole box. Recovery is then
simultaneous for any positions on the successful event with equal
labels, using congruent lifts at the same sample. -/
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


theorem FamilyRows.curve_compare (Q : FamilyRows U C L K H axis S)
    {R : FamilyCurve Q.family A t} (h : CurveNear R L x y)
    (hu : Nil.integral u) (hb : ∀ i, |u i| ≤ (2:ℝ)^n)
    (hs : Nil.integral (t (x,u) - tripleCenter s))
    (hs' : Nil.integral (t (y,u) - tripleCenter s'))
    (hx : S s) (hy : S s') (he : Q.label s = Q.label s') :
    RowsClose H axis s s' :=
  Q.compare s s' hx hy he (near_of_curve h hu hb hs hs')

theorem FamilyRows.curve_rows (Q : FamilyRows U C L K H axis S)
    (hn : 1 ≤ n) (hm : m ≤ A*n) (ht : JointFamily (fun _ => 1) t) :
    ∃ R : FamilyCurve Q.family A t,
      ∀ u : Sample m, Nil.integral u → (∀ i, |u i| ≤ (2:ℝ)^n) →
      ∀ x y : ℤ, CurveNear R L x y → ∀ s s' : Point (ZMod p),
        Nil.integral (t (x,u) - tripleCenter s) →
        Nil.integral (t (y,u) - tripleCenter s') →
        S s → S s' → Q.label s = Q.label s' → RowsClose H axis s s' := by
  obtain ⟨R⟩ := Q.family.curves hn hm ht
  exact ⟨R,fun _ hu hb _ _ h _ _ hs hs' => Q.curve_compare h hu hb hs hs'⟩

#print axioms FamilyRows.curve_compare
#print axioms FamilyRows.curve_rows

end Cyclic.Orders.Joint.Radix
end
