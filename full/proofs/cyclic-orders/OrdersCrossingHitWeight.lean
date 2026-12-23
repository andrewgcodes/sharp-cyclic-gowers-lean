import OrdersCrossingHits

/-! Sum the rejection cost against the derivative spectrum.
Parseval bounds the loss uniformly in the number of frequencies.
The lower bound uses the original signed pairing at every arity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable (g : ZMod p → ZMod p → ℂ)
open Cyclic.Orders.Flag.Shift (pair pair_hat)
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {α η : ℝ}


def hitMass (α : ℝ) :=
  𝔼 t, ∑ j, ambiguity f (t,j) * hitFraction g α (t,j)

set_option maxHeartbeats 700000 in
lemma retain_row (hf : Bdd f) (hg : ∀ x, Bdd (g x)) (α : ℝ) (t : ZMod p) :
    (∑ j, shiftedMass g (t,j) * (ambiguity f (t,j) * ‖transMean g (t,j)‖^2)) ≤
      (∑ j, ambiguity f (t,j) * hitFraction g α (t,j)) + α^2 := by
  calc
    _ ≤ ∑ j, ambiguity f (t,j) * (hitFraction g α (t,j) + α^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (retain_both g hg α (t,j)) (sq_nonneg _)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
        (Gowers.spectrum_mass (f:=clockDiff f t) (Arity.clockDiff_bdd hf t)))

lemma retain_mass (hf : Bdd f) (hg : ∀ x, Bdd (g x)) (α : ℝ) :
    jointEnergy f g ≤ hitMass f g α + α^2 := by
  simpa only [jointEnergy,hitMass,expect_add_distrib,Fintype.expect_const] using
    (expect_le_expect (s:=univ) fun t _ => retain_row f g hf hg α t)

theorem original_hits (hf : Bdd f) (V : X p (r+2) → ℂ) (hv : Bdd V)
    (hη : 0 ≤ η) (hc : η ≤ (𝔼 v, avg f v * conj (V v)).re) :
    η^16 / 2 ≤ 𝔼 h, hitMass (der f h) (twoRows V h) (η^8 / 2) := by
  have he := (original_joint f hf V hv hη hc).trans
    (expect_le_expect (s:=univ) fun h _ =>
      retain_mass (der f h) (twoRows V h) (der_bound hf h) (fun _ _ => hv _) (η^8 / 2))
  rw [expect_add_distrib,Fintype.expect_const] at he
  linarith only [he,show 0 ≤ η^16 by positivity]

#print axioms retain_row
#print axioms retain_mass
#print axioms original_hits

end Cyclic.Orders.Joint.Crossing
end
