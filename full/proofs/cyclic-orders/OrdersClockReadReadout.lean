import OrdersClockReadCircle

/-! The difference between the actual lifted value
and the sum of the weighted digits is an integer. The affine
constants may depend on the chosen translate. -/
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

lemma represented {Z : ZMod p → Vec l} (hZ : Lifts b Z)
    {a : Fin r → ℕ} {z : ZMod m → Fin r → ℤ} (hz : Radix n a z)
    (y : ZMod p) (i : Fin l) :
    ∃ (c : ℝ) (P : Fin r → ℝ), |c| ≤ 1 ∧ (∀ j, |P j| ≤ 1) ∧
      ∀ x : ZMod m, ∃ u : ℤ, Z (block y x) i = c + eval P (z x) + u := by
  obtain ⟨t,ht⟩ := hZ.character i
  refine ⟨lift (t*y),fun j => lift (t*(a j:ZMod p)),lift_bound _,fun _ => lift_bound _,?_⟩
  intro x
  obtain ⟨v,hv⟩ := ht (block y x)
  let u := lift (t*y) + eval (fun j => lift (t*(a j:ZMod p))) (z x)
  have he : quotient (Z (block y x) i - u) = 0 := by
    rw [map_sub,hv,map_add,quot_int,add_zero,sub_eq_zero]
    exact (lift_eq _).trans (weight hz x t y).symm
  change ((Z (block y x) i - u : ℝ) : UnitAddCircle) = 0 at he
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one] at hj
  exact ⟨j,by change Z (block y x) i = u + j; linarith only [hj]⟩

#print axioms represented
end Cyclic.Orders.Joint.Digits
end
