import OrdersFractionRank

/-! Bound the number of unsplit words jointly
by trimming to frequent column labels. Both rank hypotheses
refer to the same retained pair domain. -/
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


theorem Raw.alphabet [NeZero p] (hd : eps h ≤ pr D)
    (h₁ : ∀ x, LineRank n (fun y => D (x,y)) (f x))
    (h₂ : ∀ y, LineRank n (fun x => D (x,y)) (fun x => f x y)) :
    ∃ S : Finset (Fin R.l → ℤ),
      S.card ≤ 2^(2*((A*t^wordExp+2)*(n+max r s))+h+1) ∧
      eps (h+1) ≤ pr (fun z : ZMod p × ZMod p => D z ∧ R.z z.1 z.2 ∈ S) := by
  have hl (x) := (R.row_rank x (h₁ x)).restrict (fun _ h => h)
    (Nat.add_le_add_left (le_max_right r s) n)
  have hr (y) := (R.col_rank y (h₂ y)).restrict (fun _ h => h)
    (Nat.add_le_add_left (le_max_left r s) n)
  choose A' ha ha' using fun x => line_count (w:=R.z x) (hl x) (R.side x)
  choose B' hb hb' using fun y => line_count (w:=fun x => R.z x y)
    (hr y) (fun x hx => R.side x y hx)
  exact joint_alphabet hd A' B' ha hb R.z
    (fun x y h => ⟨ha' x y h,hb' y x h⟩)

#print axioms Raw.alphabet

end Cyclic.Orders.Joint.Fraction
end
