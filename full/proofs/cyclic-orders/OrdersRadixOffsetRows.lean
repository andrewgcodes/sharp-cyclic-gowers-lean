import OrdersRadixOffsetLifts

/-! The same measured models serve a whole box of signed digits.
The physical base and directions are arbitrary. The digit bound does
not apply to those coefficients. -/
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
open ArrayLift (Depth Filtered fullGrading)
variable {N m : ℕ} {F : PairFamily p U C n axis} {v : ZMod N →+ Point (ZMod p)}
  {i : Fin r} {l : Fin (U*n)}
open ArrayLift (layerCost chainRate periodic_array Transport Observes)
variable {A : ℕ} {t : Sample m → Vec 3}
variable {u : Sample m} {s : Point (ZMod p)} {x y : ZMod N} {K L : ℕ}
open ArrayLift (digitLine liftLine liftLine_exact sampleLine depth_line lift_exponent)
open NearFour.Exact (center)
variable [NeZero p]


theorem FamilyRows.offset_rows (Q : FamilyRows U C L K H axis S) (hn : 1 ≤ n)
    (hm : m ≤ A*n) (b : Point (ZMod p)) (w : Fin m → Point (ZMod p)) :
    ∃ R : PeriodicFamily Q.family A (offsetLift b w),
      ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)) (x y : ZMod N),
      PeriodicNear R v L x y → ∀ d : Fin m → ℤ, (∀ i, |(d i:ℝ)| ≤ (2:ℝ)^n) →
        let s := digitLine b w d
        S (s+v x) → S (s+v y) → Q.label (s+v x) = Q.label (s+v y) →
        RowsClose H axis (s+v x) (s+v y) := by
  obtain ⟨R⟩ := Q.family.periodic hn hm (t:=offsetLift b w) (offset_depth b w)
  refine ⟨R,?_⟩
  intro N _ v x y h d hd
  have hi : Nil.integral (fun i => (d i:ℝ)) := fun i => ⟨d i,rfl⟩
  exact Q.periodic_compare h hi hd (offset_integral b w d)

#print axioms FamilyRows.offset_rows

end Cyclic.Orders.Joint.Radix
end
