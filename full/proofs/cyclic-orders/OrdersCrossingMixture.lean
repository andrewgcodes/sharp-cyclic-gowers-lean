import OrdersCrossingGain

/-! Any coefficients of total absolute mass at most one
turn a uniform error in the list of responses into the
same error for the mixture. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}


def combine (U : I → ZMod p → ℂ) (c : I → ℂ) (y : ZMod p) :=
  ∑ i, c i * U i y

omit [Fact (Nat.Prime p)] in
lemma combine_bdd {U : I → ZMod p → ℂ} (hu : ∀ i, Bdd (U i))
    {c : I → ℂ} (hc : budget c) : Bdd (combine U c) := by
  intro y
  unfold combine
  refine (norm_sum_le _ _).trans (le_trans ?_ hc)
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hu i y)

lemma combine_response (U : I → ZMod p → ℂ) (c : I → ℂ) (V : ZMod p → ℂ) :
    response (combine U c) V = ∑ i, c i * response (U i) V := by
  simp only [response,combine,sum_mul,expect_sum_comm,mul_expect,mul_assoc]

lemma combine_error {U : I → ZMod p → ℂ} {V : ZMod p → ℂ}
    {z c : I → ℂ} (hc : budget c) (hε : 0 ≤ ε)
    (he : ∀ i, ‖z i - response (U i) V‖ ≤ ε) :
    (∑ i, c i * z i).re ≤ (response (combine U c) V).re + ε := by
  rw [combine_response,add_comm,← sub_le_iff_le_add,← Complex.sub_re,← sum_sub_distrib]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i, ‖c i‖ * ε := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hε hc

theorem combine_gain [Nonempty I] {U : I → ZMod p → ℂ} {V : ZMod p → ℂ}
    {z : I → ℂ} (hz : Bdd z) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hb : separates (Fintype.card I) B δ) {k : I} (hk : 2*δ ≤ ‖z k‖)
    (he : ∀ i, ‖z i - response (U i) V‖ ≤ ε) :
    δ^2/2 ≤ (response (combine U (aligned B z)) V).re + ε :=
  (aligned_gain hδ hb hk).trans (combine_error (aligned_budget B hz) hε he)

#print axioms combine_bdd
#print axioms combine_response
#print axioms combine_error
#print axioms combine_gain

end Cyclic.Orders.Joint.Crossing
end
