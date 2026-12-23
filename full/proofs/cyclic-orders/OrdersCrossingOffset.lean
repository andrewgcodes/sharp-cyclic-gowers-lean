import OrdersCrossingBandSize
import Mathlib.Algebra.Field.ZMod

/-! Fix the offset at one frequency and keep the slope
uniform. Every other frequency sees a uniform multiplier
argument, so its conditional mean square is exact. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable [NeZero T] {ε α : ℝ}


def otherEnergy (V : ZMod p → ℂ) (j : ZMod p) :=
  ∑ l ∈ univ.erase j, ‖hat V l‖^2

lemma offset_average (j : ZMod p) (H : ZMod p → ZMod p → ℝ) :
    (𝔼 r, 𝔼 n, H r n) = 𝔼 q, 𝔼 r, H r (j*r-q) := by
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun r _ => ?_
  symm
  refine Fintype.expect_equiv ((Equiv.neg _).trans (Equiv.addLeft (j*r))) _ _ fun q => ?_
  change H r (j*r-q) = H r (j*r + -q)
  rw [sub_eq_add_neg]

lemma off_frequency (ht : T ≤ p) {j l : ZMod p} (hne : l ≠ j) (q : ZMod p) :
    (𝔼 r, ‖hat (isolate f T r (j*r-q)) l‖^2) = ‖hat f l‖^2 * (1/(T:ℝ)) := by
  simp only [isolate_hat,norm_mul,mul_pow,← mul_expect]
  congr 1
  refine Eq.trans ?_ (window_energy ht)
  refine Fintype.expect_equiv
    ((Equiv.mulLeft₀ (l-j) (sub_ne_zero.mpr hne)).trans (Equiv.addRight q)) _ _ fun r => ?_
  change ‖window T (l*r-(j*r-q))‖^2 = ‖window T ((l-j)*r+q)‖^2
  rw [show l*r-(j*r-q) = (l-j)*r+q by ring]

theorem expected_other (hf : Bdd f) (ht : T ≤ p) (j q : ZMod p) :
    (𝔼 r, otherEnergy (isolate f T r (j*r-q)) j) ≤ 1/(T:ℝ) := by
  rw [show (𝔼 r, otherEnergy (isolate f T r (j*r-q)) j) =
        (∑ l ∈ univ.erase j, ‖hat f l‖^2) * (1/(T:ℝ)) by
    unfold otherEnergy
    rw [expect_sum_comm,sum_mul]
    exact sum_congr rfl fun _ hl => off_frequency f ht (mem_erase.mp hl).1 q]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset j univ)
    (fun _ _ _ => sq_nonneg _)).trans (Gowers.spectrum_mass (f:=f) hf)

#print axioms offset_average
#print axioms off_frequency
#print axioms expected_other

end Cyclic.Orders.Joint.Crossing
end
