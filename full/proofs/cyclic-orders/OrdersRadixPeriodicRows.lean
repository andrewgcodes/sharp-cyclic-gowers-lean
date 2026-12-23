import OrdersRadixPeriodicNear

/-! Choose the entire family before the period, slope or site.
Each projected orbit has the exact return criterion given by the
corresponding two coordinates of the slope. -/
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


theorem FamilyRows.periodic_rows (Q : FamilyRows U C L K H axis S)
    (hn : 1 ≤ n) (hm : m ≤ A*n) (ht : ∀ h, Depth 0 1 (fun u => t u h)) :
    ∃ R : PeriodicFamily Q.family A t,
      (∑ i, ∑ l, (R i l).dim) ≤ r*U*layerCost 3 (C+A)*n^3 ∧
      (∀ h, 1 ≤ h → periodicLayer R h ≤ r*U*layerCost 3 (C+A)*n^(4-h)) ∧
      (∀ h, 3 < h → periodicLayer R h = 0) ∧
      ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)),
        (∀ i l, (R i l).model.Linear N ((R i l).generator v)) ∧
        (∀ i l (q : ℕ), Nil.integral ((R i l).model.pow ((R i l).generator v) q) ↔
          pairProjection p (axis i) (v q) = 0) ∧
        ∀ u : Sample m, Nil.integral u → (∀ a, |u a| ≤ (2:ℝ)^n) →
        ∀ s : Point (ZMod p), Nil.integral (t u-tripleCenter s) →
        ∀ x y : ZMod N, PeriodicNear R v L x y →
          S (s+v x) → S (s+v y) → Q.label (s+v x) = Q.label (s+v y) →
          RowsClose H axis (s+v x) (s+v y) := by
  obtain ⟨R⟩ := Q.family.periodic hn hm ht
  refine ⟨R,periodic_size R,fun _ => periodic_layer R,fun _ => periodic_above R,?_⟩
  intro N _ v
  refine ⟨fun i l => (R i l).linear v,fun i l => (R i l).returns v,?_⟩
  intro u hu hb s hs x y hd
  exact Q.periodic_compare hd hu hb hs

#print axioms FamilyRows.periodic_rows

end Cyclic.Orders.Joint.Radix
end
