import OrdersFractionBoxes

/-! The retained floors use the width budget
of the period frame. This also gives a common alphabet
without another restriction of the input. -/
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


theorem floor_width (F : Frame n B U l) (a : Fin m → Fin l) (ha : Function.Injective a)
    (hv : ∀ x y, D (x,y) → ‖f x y‖ ≤ (2:ℝ)^n) :
    ∃ W : Fin m → ℕ, (∏ i, (1+W i)) ≤ 2^B ∧
      ∀ x y, D (x,y) → ∀ i, (floors (onList a (fun x y => F.axis (f x y))) x y i).natAbs ≤ W i := by
  refine ⟨fun i => F.width (a i)+1,?_,?_⟩
  · simp only [show ∀ k : ℕ, 1+(k+1) = 2+k by intro k;omega]
    exact (product_subfamily a ha _).trans F.product
  intro x y h i
  have he := Periods.mask_bound univ (F.bound _ (hv x y h)) (a i)
  simpa only [Periods.mask,mem_univ,if_true,floors,onList] using he

#print axioms floor_width

end Cyclic.Orders.Joint.Fraction
end
