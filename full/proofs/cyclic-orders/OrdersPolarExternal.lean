import OrdersPolarSubstitution

/-! Round the fixed generators of the external
integer table. Their field character is kept exactly, with
no corresponding positions in the internal list. -/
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


def roundedSum (a : Vec k) (z : Fin k → ℤ) := ∑ j, z j * round (a j)

def external (p : ℕ) (a : Vec k) (z : Fin k → ℤ) : ZMod p := roundedSum a z

lemma table_error (a : Vec k) (hz : ∀ i, |(z i:ℝ)| ≤ H) :
    |ev a z - (roundedSum a z:ℝ)| ≤ (k:ℝ)*H := by
  simp only [ev,zsmul_eq_mul,roundedSum,Int.cast_sum,Int.cast_mul,← sum_sub_distrib]
  conv_rhs => lhs; rw [← Fintype.card_fin k]
  apply sum_bound
  intro i
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((abs_sub_round _).trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans (hz i)

variable [NeZero p]

omit [NeZero p] in
lemma clock_int (hl : Congruent (letters p b) y l) (ξ : ZMod p) :
    ∃ u : ℤ, (ξ.val:ℝ)*l 0 - (ξ.val:ℝ)*y.val/p = u := by
  obtain ⟨c,hc⟩ := clock_congr hl
  refine ⟨(ξ.val:ℤ)*c,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,← hc]
  ring

lemma table_int (hl : Congruent (letters p b) y l) (a : Vec k) (z : Fin k → ℤ) :
    ∃ u : ℤ, (roundedSum a z:ℝ)*l 0 - ((external p a z).val:ℝ)*y.val/p = u := by
  obtain ⟨c,hc⟩ := clock_congr hl
  obtain ⟨q,hq⟩ := turn_of_cast (d:=roundedSum a z) (a:=external p a z) rfl
  refine ⟨roundedSum a z*c+q*(y.val:ℤ),?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,← hc,← hq]
  ring

theorem open_table (hl : Congruent (letters p b) y l) (a : Vec k)
    (hz : ∀ i, |(z i:ℝ)| ≤ H) :
    ∃ u : ℤ, |ev a z*l 0 - ((external p a z).val:ℝ)*y.val/p-u| ≤ (k:ℝ)*H*‖l‖ := by
  obtain ⟨u,hu⟩ := table_int hl a z
  refine ⟨u,?_⟩
  rw [← hu,sub_sub_sub_cancel_right,← sub_mul,abs_mul,← Real.norm_eq_abs (l 0)]
  have hh := table_error a hz
  exact mul_le_mul hh (norm_le_pi_norm _ _) (norm_nonneg _) ((abs_nonneg _).trans hh)

#print axioms table_error
#print axioms clock_int
#print axioms table_int
#print axioms open_table

end Cyclic.Orders.Joint.Polarize
end
