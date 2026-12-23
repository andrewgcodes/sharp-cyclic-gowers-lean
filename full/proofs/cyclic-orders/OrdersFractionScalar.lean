import OrdersArbitrarySheet
import SharpCoordIrrational

/-! A single irrational combination detects the
integer kernel of an integral vector readout in every
dimension. Only the integer kernel must agree. -/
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


lemma dot_of_linear (L : Vec d →ₗ[ℝ] ℝ) :
    ∃ u : Vec d, ∀ x, dot u x = L x := by
  refine ⟨fun i => L (Pivot.axis i),fun x => ?_⟩
  rw [Periods.dot_apply]
  conv_rhs => rw [← Pivot.expansion x,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem scalarize (L : Vec d →ₗ[ℝ] Vec r) (hL : ∀ x, integral x → integral (L x)) :
    ∃ (u : Vec d) (w : Vec r), (∀ x, dot u x = dot w (L x)) ∧
      ∀ x, integral x → (dot u x = 0 ↔ L x = 0) := by
  obtain ⟨w,hw⟩ := Sharp.Obstruction.exists_irrational r
  obtain ⟨u,hu⟩ := dot_of_linear ((dot w).comp L)
  refine ⟨u,w,hu,fun x hx => ?_⟩
  rw [hu,LinearMap.comp_apply]
  refine ⟨fun he => ?_,fun hz => by rw [hz,map_zero]⟩
  obtain ⟨z,hz⟩ := cast_surj (hL x hx)
  rw [← hz] at he ⊢
  by_cases h : z = 0
  · rw [h,map_zero]
  exfalso
  apply hw z h 0
  rw [Int.cast_zero,← he,Periods.dot_apply]
  change (∑ i, (z i:ℝ)*w i) = _
  exact sum_congr rfl fun j _ => (mul_comm _ _)

#print axioms dot_of_linear
#print axioms scalarize

end Cyclic.Orders.Joint.Fraction
end
