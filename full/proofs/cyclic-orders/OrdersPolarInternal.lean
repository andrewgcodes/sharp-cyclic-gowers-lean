import OrdersPolarDiagonal
import OrdersGowersExactFourRound

/-! Expose the lattice-integral part of each top
coefficient using only the clock and one ordinary character
per entry. The real residual is uniform in the coefficient. -/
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


def letters (p : ℕ) (b : Vec d) : Fin (d+1) → ZMod p :=
  Fin.cons 1 (fun i => (round (b i) : ZMod p))

def mainRow (b : Vec d) (i : Fin d) : Vec (d+1) →ₗ[ℝ] ℝ :=
  (round (b i):ℝ) • (LinearMap.proj 0) - LinearMap.proj i.succ

lemma row_apply (b : Vec d) (i : Fin d) (l : Vec (d+1)) :
    mainRow b i l = (round (b i):ℝ)*l 0 - l i.succ := rfl

lemma row_error (b : Vec d) (i : Fin d) (l : Vec (d+1)) :
    |b i*l 0 - mainRow b i l| ≤ 2*‖l‖ := by
  have h := (abs_sub_round (b i)).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hv (j) : |l j| ≤ ‖l‖ := by rw [← Real.norm_eq_abs];exact norm_le_pi_norm _ _
  rw [row_apply,show b i*l 0 - ((round (b i):ℝ)*l 0-l i.succ) =
    (b i-round (b i))*l 0+l i.succ by ring,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hv _))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hv _)

variable [NeZero p]

omit [NeZero p] in
lemma clock_congr (hl : Congruent (letters p b) y l) :
    ∃ z : ℤ, l 0 - (y.val:ℝ)/p = z := by
  simpa only [letters,Fin.cons_zero,one_mul] using hl 0

lemma row_integral (hl : Congruent (letters p b) y l) (i : Fin d) :
    ∃ z : ℤ, mainRow b i l = z := by
  obtain ⟨z,hz⟩ := clock_congr hl
  obtain ⟨a,ha⟩ := hl i.succ
  simp only [letters,Fin.cons_succ] at ha
  obtain ⟨u,hu⟩ := turn_of_cast (d := round (b i)*(y.val:ℤ))
    (a := (round (b i):ZMod p)*y) (by simp)
  rw [Int.cast_mul,Int.cast_natCast] at hu
  refine ⟨round (b i)*z+u-a,?_⟩
  rw [row_apply,Int.cast_sub,Int.cast_add,Int.cast_mul,← hz,← hu,← ha]
  ring

#print axioms clock_congr
#print axioms row_integral
#print axioms row_error

end Cyclic.Orders.Joint.Polarize
end
