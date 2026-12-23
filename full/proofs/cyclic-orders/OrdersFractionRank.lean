import OrdersFractionAffine

/-! On an actual line the selected integer
coordinates are exactly the difference of two affine
observations. The other label remains fixed in this
calculation. -/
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
variable {h : ℕ} (R : Raw A t D Z Y f)


theorem Raw.row_rank (x : ZMod p) (hf : LineRank n (fun y => D (x,y)) (f x)) :
    LineRank (n+s) (fun y => D (x,y)) (fun y => cast R.l (R.z x y)) := by
  let L : Vec s →ₗ[ℝ] Vec R.l :=
    LinearMap.pi fun i => (R.P i).right + (R.P i).bil (Z x)
  let c := fun i => (R.P i).const + (R.P i).left (Z x)
  refine line_minus hf R.test Y L c ?_
  intro y hy
  rw [R.subtract hy]
  congr 1
  funext i
  change (R.P i).eval (Z x) (Y y) = c i + ((R.P i).right (Y y) + (R.P i).bil (Z x) (Y y))
  unfold c BiAffine.eval
  ring

theorem Raw.col_rank (y : ZMod p)
    (hf : LineRank n (fun x => D (x,y)) (fun x => f x y)) :
    LineRank (n+r) (fun x => D (x,y)) (fun x => cast R.l (R.z x y)) := by
  let L : Vec r →ₗ[ℝ] Vec R.l :=
    LinearMap.pi fun i => (R.P i).left + (R.P i).bil.flip (Y y)
  let c := fun i => (R.P i).const + (R.P i).right (Y y)
  refine line_minus hf R.test Z L c ?_
  intro x hx
  rw [R.subtract hx]
  congr 1
  funext i
  change (R.P i).eval (Z x) (Y y) = c i + ((R.P i).left (Z x) + (R.P i).bil (Z x) (Y y))
  unfold c BiAffine.eval
  ring

#print axioms Raw.row_rank
#print axioms Raw.col_rank

end Cyclic.Orders.Joint.Fraction
end
