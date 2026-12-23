import OrdersClockReadBase

/-! Turn each radix weight into its actual residue
on the prime cycle. Summing the resulting bounded coefficients
recovers the character exactly in the additive circle. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}



open NearFour.Metric (quotient quot_int)
open Menu (eval)

def lift (x : ZMod p) := (x.val:ℝ)/p

lemma lift_bound (x : ZMod p) : |lift x| ≤ 1 := by
  unfold lift
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one (Nat.cast_pos.mpr (NeZero.pos p))).mpr (Nat.cast_le.mpr x.val_lt.le)

lemma lift_eq (x : ZMod p) : quotient (lift x) = ZMod.toAddCircle x := by
  rw [ZMod.toAddCircle_apply];rfl

def angle (u : ZMod p) : ZMod p →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun t => ZMod.toAddCircle (u*t)) (by intro x y;rw [mul_add,map_add])

lemma weight {a : Fin r → ℕ} {z : ZMod m → Fin r → ℤ} (hz : Radix n a z)
    (x : ZMod m) (u y : ZMod p) :
    quotient (lift (u*y) + eval (fun j => lift (u*(a j:ZMod p))) (z x)) =
      angle u (block y x) := by
  have he := congrArg (fun i : ℤ => (i:ZMod p)) (hz.2.2.2 x)
  simp only [Int.cast_natCast,Int.cast_sum,Int.cast_mul] at he
  have hw : (x.val:ZMod p) = eval (fun j => (a j:ZMod p)) (z x) := by
    simpa only [eval,zsmul_eq_mul] using he
  rw [map_add,lift_eq,block,map_add,hw,← Menu.eval_map,← Menu.eval_map]
  simp only [lift_eq]
  rfl

#print axioms weight
end Cyclic.Orders.Joint.Digits
end
