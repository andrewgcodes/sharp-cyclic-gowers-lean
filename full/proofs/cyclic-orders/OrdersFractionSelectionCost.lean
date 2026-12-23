import OrdersFractionFloors

/-! Restrict the integer rows without changing
the tuple. Price the joint alphabet from the actual row
and column ranks and the enlarged visible dimensions. -/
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
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale] {E : ZMod p × ZMod p → Prop}


def Raw.restrict (R : Raw A t D Z Y f) (he : ∀ x, E x → D x) : Raw A t E Z Y f :=
  ⟨R.m,R.l,R.a,R.q,R.v,R.P,R.z,R.injective,R.left,R.width,R.pos,
    fun x y h => R.side x y (he _ h),fun x y h => R.equation x y (he _ h),R.span⟩

def menuCost (B : ℕ) := 4*(B+2)*B + 9*B + 1

lemma menu_cost (ht : 2 ≤ t) (hr : r ≤ B*t^labelExp) (hs : s ≤ B*t^labelExp) :
    2*((B*t^wordExp+2)*(B*t^labelExp+max r s))+9*(B*t^labelExp)+1 ≤
      menuCost B*t^entropyExp := by
  have hm := max_le hr hs
  have h₁ : t^labelExp ≤ t^entropyExp := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have h₂ : 2 ≤ 2*t^wordExp := Nat.le_mul_of_pos_right _ (by positivity)
  have h₃ : 1 ≤ t^entropyExp := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2*((B*t^wordExp+2*t^wordExp)*(B*t^labelExp+B*t^labelExp)) +
        9*(B*t^entropyExp)+t^entropyExp := by gcongr
    _ = _ := by
      unfold menuCost
      rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..]
      ring

#check Raw.restrict
#print axioms menu_cost

end Cyclic.Orders.Joint.Fraction
end
