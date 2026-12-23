import OrdersFractionCongruent

/-! Recombine the exceptional periods and the
complementary moderate coordinates in one real equation
for every linear functional of the period tuple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
open NearFour.Exact.Periods (idx subsetVec)
variable [Tall.Scale] {r' s' : ℕ}
    {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'}


theorem rejoin (E : Finset (Fin l)) (v : ZMod p → ZMod p → Vec l)
    (R : Raw A t D Z Y (fun x y => subsetVec Eᶜ (v x y))) (u : Vec l) :
    ∃ (P : BiAffine r s) (b : Vec (E.card+R.m)) (c : Vec R.l), ∀ x y, D (x,y) →
      dot u (v x y) = P.eval (Z x) (Y y) + dot b (onList (pick E R.a) v x y) +
        dot c (cast R.l (R.z x y)) := by
  obtain ⟨P,b,c,hP⟩ := R.readout (subsetVec Eᶜ u)
  refine ⟨P,Fin.append (subsetVec E u) b,c,?_⟩
  intro x y h
  change dot u (v x y) = _ + dot (Fin.append (subsetVec E u) b) (v x y ∘ pick E R.a) + _
  rw [Periods.partition E,hP x y h,pick_eval,Periods.dot_apply c]
  change _ = _ + ∑ j, c j*(R.z x y j:ℝ)
  ring

theorem rejoin_angles (E : Finset (Fin l)) (v : ZMod p → ZMod p → Vec l)
    (R : Raw A t D Z Y (fun x y => subsetVec Eᶜ (v x y))) (w : Vec (E.card+R.m))
    (L : Vec l →ₗ[ℝ] ℝ) :
    ∃ (P : BiAffine r s) (b : Vec (E.card+R.m)) (c : Vec R.l), ∀ x y, D (x,y) →
      L (v x y) = P.eval (Z x) (Y y) + dot b (angles (onList (pick E R.a) v) w x y) +
        dot b (cast (E.card+R.m) (floors (onList (pick E R.a) v) x y)) + dot c (cast R.l (R.z x y)) := by
  obtain ⟨u,hu⟩ := dot_of_linear L
  obtain ⟨P,b,c,hP⟩ := rejoin E v R u
  refine ⟨translate P (dot b w),b,c,?_⟩
  intro x y h
  rw [← hu,hP x y h,parts (onList (pick E R.a) v) w x y,map_add,map_add,translate_eval]
  ring

#print axioms rejoin
#print axioms rejoin_angles

end Cyclic.Orders.Joint.Fraction
end
