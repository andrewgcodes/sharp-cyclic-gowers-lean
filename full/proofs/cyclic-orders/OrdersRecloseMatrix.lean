import OrdersRecloseReselect

/-! Round only the map inside the congruence. The
rounded map preserves the integer lattice exactly, and the
remaining real map has a height bound independent of the
original coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
variable {d q m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Vec m →ₗ[ℝ] Vec q) (A : Vec m →ₗ[ℝ] V) (χ : Vec q →ₗ[ℝ] V)


def whole : Vec m →ₗ[ℝ] Vec q :=
  Fintype.linearCombination ℝ (fun j i => (⌊B (axis j) i⌋:ℝ))

lemma whole_apply (w : Vec m) (i : Fin q) :
    whole B w i = ∑ j, w j * (⌊B (axis j) i⌋:ℝ) := by
  simp only [whole,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma whole_integer {w : Vec m} (hw : integral w) : integral (whole B w) := by
  choose z hz using hw
  intro i
  exact ⟨∑ j, z j * ⌊B (axis j) i⌋,by simp only [whole_apply,hz,Int.cast_sum,Int.cast_mul]⟩

def small := B - whole B

lemma small_apply (w : Vec m) (i : Fin q) :
    small B w i = ∑ j, w j * Int.fract (B (axis j) i) := by
  rw [small,LinearMap.sub_apply,Pi.sub_apply,whole_apply]
  conv_lhs => lhs;rw [← expansion w,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Int.fract,mul_sub,sum_sub_distrib]

lemma small_bound (w : Vec m) : ‖small B w‖ ≤ m*‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,small_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => ‖w‖) ?_).trans ?_)
  · intro j _
    rw [abs_mul,abs_of_nonneg (Int.fract_nonneg (B (axis j) i))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans
      (Coord.abs_coord_le w j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms whole_integer
#print axioms small_bound

end Cyclic.Orders.Joint.Reclose
end
