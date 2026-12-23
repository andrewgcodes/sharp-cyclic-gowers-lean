import OrdersCrossingOriginal

/-! Test both coefficients at a common frequency.
The discarded product of squared magnitudes costs at most
the square of the threshold, even if both tests fail. -/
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


def shifted (t s v : ZMod p) := Flag.Shift.pair (g (t+s)) (g s) v

omit [NeZero p] in
lemma shifted_bdd (hg : ∀ x, Bdd (g x)) (t s v : ZMod p) : Bdd (shifted g t s v) := by
  intro x
  rw [shifted,Flag.Shift.pair,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hg _ _) (norm_nonneg _) (hg _ _)

omit [NeZero p] in
lemma transposed_bdd (hg : ∀ x, Bdd (g x)) (t u : ZMod p) : Bdd (transposed g t u) := by
  intro x
  rw [transposed,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hg _ _) (norm_nonneg _) (hg _ _)

lemma hat_bdd {u : ZMod p → ℂ} (hu : Bdd u) (j : ZMod p) : ‖hat u j‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro x _
  rw [norm_mul,Complex.norm_conj,norm_chi,mul_one]
  exact hu x

lemma transMean_square (z : Plane p) :
    ‖transMean g z‖^2 ≤ 𝔼 u, ‖hat (transposed g z.1 u) z.2‖^2 := by
  unfold transMean
  refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K:=ℂ)) 2).trans ?_
  exact expect_power _ (fun _ => norm_nonneg _) (by decide : 0 < 2)

def both (α : ℝ) (z : Plane p) (s v u : ZMod p) :=
  α ≤ ‖hat (shifted g z.1 s v) z.2‖ ∧ α ≤ ‖hat (transposed g z.1 u) z.2‖

def hitFraction (α : ℝ) (z : Plane p) :=
  𝔼 s, 𝔼 v, 𝔼 u, if both g α z s v u then (1:ℝ) else 0

theorem retain_both (hg : ∀ x, Bdd (g x)) (α : ℝ) (z : Plane p) :
    shiftedMass g z * ‖transMean g z‖^2 ≤ hitFraction g α z + α^2 := by
  have hn : 0 ≤ shiftedMass g z :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (transMean_square g z) hn).trans ?_
  have h (s v u : ZMod p) :
      ‖hat (shifted g z.1 s v) z.2‖^2 * ‖hat (transposed g z.1 u) z.2‖^2 ≤
        (if both g α z s v u then 1 else 0) + α^2 := by
    have ht := pow_le_one₀ (norm_nonneg _) (hat_bdd (transposed_bdd g hg z.1 u) z.2) (n:=2)
    have hu := pow_le_one₀ (norm_nonneg _) (hat_bdd (shifted_bdd g hg z.1 s v) z.2) (n:=2)
    by_cases he : both g α z s v u
    · rw [if_pos he]
      exact (mul_le_one₀ hu (sq_nonneg _) ht).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [if_neg he,zero_add]
    unfold both at he
    rcases not_and_or.mp he with ha|ha
    · exact (mul_le_of_le_one_right (sq_nonneg _) ht).trans
        (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge ha) 2)
    exact (mul_le_of_le_one_left (sq_nonneg _) hu).trans
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge ha) 2)
  have he := expect_le_expect (s:=univ) (fun s _ =>
    expect_le_expect (s:=univ) (fun v _ =>
      expect_le_expect (s:=univ) (fun u _ => h s v u)))
  simp only [shifted,expect_add_distrib,Fintype.expect_const] at he
  unfold shiftedMass hitFraction
  rw [expect_mul]
  conv_lhs =>
    arg 2
    ext s
    rw [expect_mul]
    arg 2
    ext v
    rw [mul_expect]
  exact he

#print axioms shifted_bdd
#print axioms transposed_bdd
#print axioms hat_bdd
#print axioms transMean_square
#print axioms retain_both

end Cyclic.Orders.Joint.Crossing
end
