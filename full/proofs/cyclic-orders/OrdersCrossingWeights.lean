import OrdersCrossingCommon

/-! Use powers of one plus the score magnitude. After
normalization the score phases can be aligned directly
without adjoining rotated copies of the list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {δ : ℝ}


def bias (B : ℕ) (z : I → ℂ) (i : I) := (1+‖z i‖)^B

def totalBias (B : ℕ) (z : I → ℂ) := ∑ i, bias B z i

def share (B : ℕ) (z : I → ℂ) (i : I) := bias B z i / totalBias B z

def aligned (B : ℕ) (z : I → ℂ) (i : I) : ℂ := (share B z i:ℂ) * conj (z i)

omit [Fintype I] in
lemma bias_pos (B : ℕ) (z : I → ℂ) (i : I) : 0 < bias B z i := by
  unfold bias
  positivity

lemma total_pos [Nonempty I] (B : ℕ) (z : I → ℂ) : 0 < totalBias B z :=
  sum_pos (fun i _ => bias_pos B z i) univ_nonempty

lemma share_nonneg [Nonempty I] (B : ℕ) (z : I → ℂ) (i : I) : 0 ≤ share B z i :=
  (div_pos (bias_pos B z i) (total_pos B z)).le

lemma share_sum [Nonempty I] (B : ℕ) (z : I → ℂ) : (∑ i, share B z i) = 1 := by
  unfold share
  rw [← sum_div]
  exact div_self (total_pos B z).ne'

theorem aligned_budget [Nonempty I] (B : ℕ) {z : I → ℂ} (hz : Bdd z) :
    budget (aligned B z) := by
  refine le_trans (sum_le_sum (fun i _ => ?_)) (share_sum B z).le
  rw [aligned,norm_mul,Complex.norm_real,Real.norm_of_nonneg (share_nonneg B z i),Complex.norm_conj]
  exact mul_le_of_le_one_right (share_nonneg B z i) (hz i)

lemma aligned_pairing (B : ℕ) (z : I → ℂ) :
    (∑ i, aligned B z i * z i).re = ∑ i, share B z i * ‖z i‖^2 := by
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [aligned,mul_assoc,mul_comm (conj (z i)),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.ofReal_re]

#print axioms bias_pos
#print axioms total_pos
#print axioms share_nonneg
#print axioms share_sum
#print axioms aligned_budget
#print axioms aligned_pairing

end Cyclic.Orders.Joint.Crossing
end
