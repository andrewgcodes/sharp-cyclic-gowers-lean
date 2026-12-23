import OrdersDilationSpectrum

noncomputable section
namespace Cyclic.Orders.Joint.Dilation
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {p B r M : ℕ} [Fact (Nat.Prime p)] [NeZero B]

def error (S : ZMod p → Prop) (B : ℕ) [NeZero B] (s : Seed p M r) :=
  ∑ z ∈ (univ : Finset (ZMod p × ZMod p)).erase 0, ‖term S B s 0 z‖

lemma error_nn (S : ZMod p → Prop) (B : ℕ) [NeZero B] (s : Seed p M r) :
    0 ≤ error S B s := sum_nonneg fun _ _ => norm_nonneg _

lemma term_norm (S : ZMod p → Prop) (B : ℕ) [NeZero B] (s : Seed p M r)
    (t : ZMod p) (z : ZMod p × ZMod p) :
    ‖term S B s t z‖ =
      mass S z.1 * mass S z.2 * ‖bias B s.2 (z.2 - mult s.1*z.1)‖ := by
  rw [term,norm_mul,norm_mul,norm_chi,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mass_nn ..) (mass_nn ..))]

lemma uniform_error (S : ZMod p → Prop) (B : ℕ) [NeZero B] (s : Seed p M r) (t : ZMod p) :
    ‖signal S B s t - ((pr S ^ 4:ℝ):ℂ)‖ ≤ error S B s := by
  rw [expansion,← origin B S s t,← sum_erase_eq_sub (mem_univ _)]
  exact (norm_sum_le _ _).trans (sum_le_sum fun z _ => by rw [term_norm,term_norm])

theorem mean_error [NeZero M] (S : ZMod p → Prop) (hb : B ≤ p) (hM : M < p)
    {ε : ℝ} (he : 0 ≤ ε) (hn : 1/(B:ℝ)^r ≤ ε^2) :
    (𝔼 s : Seed p M r, error S B s) ≤ pr S ^ 2 * (1/M + ε) := by
  let L := 1/(M:ℝ) + ε
  let w := fun z : ZMod p × ZMod p => mass S z.1 * mass S z.2
  have hw (z) : 0 ≤ w z := mul_nonneg (mass_nn ..) (mass_nn ..)
  have ht : ∑ z, w z = pr S ^ 2 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul,total,sq]
  simp only [error,expect_sum_comm]
  rw [← ht,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset (0 : ZMod p × ZMod p) univ)
    (fun i _ _ => mul_nonneg (hw i) (show 0 ≤ L by unfold L;positivity)))
  apply sum_le_sum
  intro z hz
  simp only [term_norm,← mul_expect]
  exact mul_le_mul_of_nonneg_left (random_frequency hb hM he hn _ _
    (mem_erase.mp hz).1) (hw z)

#print axioms uniform_error
#print axioms mean_error
end Cyclic.Orders.Joint.Dilation
end
