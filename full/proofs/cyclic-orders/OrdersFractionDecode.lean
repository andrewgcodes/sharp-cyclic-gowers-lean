import OrdersFractionRaw

/-! All linear functionals use the same selected
integer tuple and the same complementary positions. Only
the coefficients of the final readout change. -/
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
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale]
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


theorem Raw.readout (R : Raw A t D Z Y f) (u : Vec d) :
    ∃ (P : BiAffine r s) (b : Vec R.m) (c : Vec R.l),
      ∀ x y, D (x,y) → dot u (f x y) = P.eval (Z x) (Y y) +
        (∑ j, b j*f x y (R.a j)) + ∑ i, c i*(R.z x y i:ℝ) := by
  obtain ⟨b,c,hc⟩ := R.span u
  let w := fun i => c i / (R.q:ℝ)
  refine ⟨combine w R.P,b,w,?_⟩
  intro x y hx
  have hq : (R.q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt R.pos)
  have he (i) : c i * (∑ j, (R.v i j : ℝ)*f x y j) =
      w i * (R.P i).eval (Z x) (Y y) + w i * R.z x y i := by
    rw [← mul_add,← R.equation _ _ hx,← mul_assoc]
    exact congrArg (· * _) (div_mul_cancel₀ _ hq).symm
  rw [Periods.dot_apply,eval_expansion hc,eval_combine]
  simp only [he,sum_add_distrib]
  ring

#print axioms Raw.readout

end Cyclic.Orders.Joint.Fraction
end
