import OrdersPolarInternal

/-! Use only the integral part of the coefficient
against the unbounded representative of the top congruence.
All errors use the bounded lift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_of_cast turn_add sum_bound)
open NearFour.Exact.Periods (dot dot_apply)
open Coord (integral)
variable {d k n : ℕ} {ξ y : ZMod p} {l : Vec (d+1)} {b Y v : Vec d}


def inside (b Y : Vec d) : Vec (d+1) →ₗ[ℝ] ℝ := ∑ i, Y i • mainRow b i

lemma inside_apply (b Y : Vec d) (l : Vec (d+1)) :
    inside b Y l = ∑ i, Y i * mainRow b i l := by
  simp only [inside,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

lemma inside_error {H : ℝ} (b : Vec d) (l : Vec (d+1)) (hv : ‖v‖ ≤ H) :
    |dot b v*l 0 - inside b v l| ≤ (d:ℝ)*(H*(2*‖l‖)) := by
  rw [dot_apply,inside_apply,sum_mul,← sum_sub_distrib]
  conv_rhs => lhs; rw [← Fintype.card_fin d]
  apply sum_bound
  intro i
  rw [mul_comm (b i),mul_assoc,← mul_sub,abs_mul]
  have h : |v i| ≤ H := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hv
  exact mul_le_mul h (row_error b i l) (abs_nonneg _) ((abs_nonneg _).trans h)

lemma inside_integral [NeZero p] (hl : Congruent (letters p b) y l) (hi : integral (v-Y)) :
    ∃ z : ℤ, inside b v l - inside b Y l = z := by
  choose a ha using hi
  choose c hc using row_integral hl
  refine ⟨∑ i, a i*c i,?_⟩
  rw [inside_apply,inside_apply,← sum_sub_distrib,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul,Int.cast_mul,← ha,← hc,Pi.sub_apply]

theorem open_top [NeZero p] {H : ℝ} (hl : Congruent (letters p b) y l)
    (hv : ‖v‖ ≤ H) (hi : integral (v-Y)) :
    ∃ z : ℤ, |dot b v*l 0 - inside b Y l - z| ≤ (d:ℝ)*(H*(2*‖l‖)) := by
  obtain ⟨z,hz⟩ := inside_integral hl hi
  refine ⟨z,?_⟩
  rw [← hz,sub_sub_sub_cancel_right]
  exact inside_error b l hv

#print axioms inside_error
#print axioms inside_integral
#print axioms open_top

end Cyclic.Orders.Joint.Polarize
end
