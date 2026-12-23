import OrdersRadixReadFamily

/-! A single polynomial curve records the whole sample array
for one measured pair block. The estimate applies to both metrics
and to every integer site in the box. -/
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


structure PairCurve (F : PairFamily p U C n axis) (A : ℕ) (t : ℤ × Sample m → Vec 3)
    (i : Fin r) (l : Fin (U*n)) where
  dim : ℕ
  size : dim ≤ layerCost 3 (C+A)*n^2
  model : Model dim
  step : model.step = 3
  realized : model.Realized
  rationality : model.Rationality 1
  height : model.PresentationHeight 1
  layers : profile model.w 3 (layerCost 3 (C+A)) n
  path : ℤ → Vec dim
  curve : model.Curve path
  controls : Uniform (F.model i l) model (fun y => F.point i l (t y)) path n (chainRate 3 (C+A))

theorem PairFamily.curve (F : PairFamily p U C n axis) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (ht : JointFamily (fun _ => 1) t) (i : Fin r) (l : Fin (U*n)) :
    Nonempty (PairCurve F A t i l) := by
  have h := F.step i l
  have hp : profile (F.model i l).w (F.model i l).step (C+A) n := by
    rw [h]
    exact (F.layers i l).enlarge (Nat.le_add_right ..) le_rfl
  have hm' : m ≤ (C+A)*n := hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have hc := array_curve (F.integer i l) (F.signed i l) (F.joint ht i l) hp
    (by rw [h]; decide) hn hm'
  rw [h] at hc
  obtain ⟨e,he,G,hg,hr,h₁,h₂,hl,g,hg',hu⟩ := hc
  exact ⟨⟨e,he,G,hg,hr,h₁,h₂,hl,g,hg',hu⟩⟩

abbrev FamilyCurve (F : PairFamily p U C n axis) (A : ℕ) (t : ℤ × Sample m → Vec 3) :=
  ∀ i l, PairCurve F A t i l

theorem PairFamily.curves (F : PairFamily p U C n axis) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (ht : JointFamily (fun _ => 1) t) : Nonempty (FamilyCurve F A t) :=
  ⟨fun i l => Classical.choice (F.curve hn hm ht i l)⟩

#print axioms PairFamily.curve
#print axioms PairFamily.curves

end Cyclic.Orders.Joint.Radix
end
