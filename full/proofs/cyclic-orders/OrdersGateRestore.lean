import OrdersGateResidue

/-! Adding the bounded short coordinates restores an
integral representative. It differs from the original one by
an actual combination of periods, preserving all torsion. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

namespace Frame
variable (P : Frame B r a)

lemma integral_of_eq {x y : ℝ} (h : quotient x = quotient y) :
    ∃ z : ℤ, x = y + (z:ℝ) := by
  rw [← sub_eq_zero,← map_sub] at h
  change ((x-y : ℝ) : UnitAddCircle) = 0 at h
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul,mul_one] at hz
  exact ⟨z,by linarith only [hz]⟩

theorem restore (x : Z d) (t : Fin r → ℝ)
    (h : ∀ i, quotient (t i) = quotient (P.c (realZ x) i)) :
    ∃ w : Z d, read B w = read B x ∧
      realZ w = P.remainder (realZ x) + ∑ i ∈ P.short, t i • realZ (P.v i) := by
  choose z hz using fun i => integral_of_eq (h i)
  refine ⟨x + ∑ i ∈ P.short, z i • P.v i,?_,?_⟩
  · rw [map_add,map_sum]
    simp only [map_zsmul,P.zero,smul_zero,sum_const_zero,add_zero]
  rw [map_add,map_sum,remainder]
  simp only [hz,add_smul,sum_add_distrib,Int.cast_smul_eq_zsmul,map_zsmul]
  abel

#print axioms restore
end Frame
end Cyclic.Orders.Joint.Gate
end
