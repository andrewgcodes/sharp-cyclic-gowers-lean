import OrdersPolarExternal

/-! Read the entire scalar formula on small
displacements with the external character subtracted.
The clock and top rows form the only internal letters. -/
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
open Denom.Exact (ev)
variable {a : Vec k} {z : Fin k → ℤ} {H : ℝ}


def opened (u : ℝ) (b Y : Vec d) : Vec (d+1) →ₗ[ℝ] ℝ :=
  u • (LinearMap.proj 0) + inside b Y

theorem opening [NeZero p] (χ : Fin r → ZMod p) {u : ℝ}
    (he : (ξ.val:ℝ) = u + dot b v + ev a z)
    (hv : ‖v‖ ≤ H) (hi : integral (v-Y)) (hz : ∀ i, |(z i:ℝ)| ≤ H) :
    Tracks (letters p b) χ ((2*(d:ℝ)+k)*H) (opened u b Y) (ξ - external p a z) := by
  intro y l w hl _
  obtain ⟨q,hq⟩ := open_top hl hv hi
  obtain ⟨m,hm⟩ := open_table hl a hz
  obtain ⟨c,hc⟩ := clock_int hl ξ
  obtain ⟨j,hj⟩ := turn_add (ξ - external p a z) (external p a z) y
  rw [sub_add_cancel] at hj
  refine ⟨q+m-c-j,?_⟩
  have hh : 0 ≤ H := (norm_nonneg _).trans hv
  have hO : opened u b Y l = u*l 0 + inside b Y l := rfl
  rw [hO,Int.cast_sub,Int.cast_sub,Int.cast_add,← hc,← hj]
  refine le_trans (le_of_eq (congrArg abs (show _ =
    (dot b v*l 0-inside b Y l-q)+(ev a z*l 0-((external p a z).val:ℝ)*y.val/p-m) by
      rw [he];ring))) ?_
  refine ((abs_add_le _ _).trans (add_le_add hq hm)).trans ?_
  refine le_trans (le_of_eq (show _ = (2*(d:ℝ)+k)*H*‖l‖ by ring)) ?_
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

#print axioms opening

end Cyclic.Orders.Joint.Polarize
end
