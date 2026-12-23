import OrdersCrossingBlend

/-! A large transposed coefficient forces a public pair of
entries at the very same frequency. The bound is independent
of the cardinality of the list. -/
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
variable {I : Type} [Fintype I]


lemma columns_fourier (A : I → ZMod p → ZMod p → ℂ) (c : ZMod p → I → ℂ)
    (t u j : ZMod p) :
    hat (transposed (blend A c) t u) j =
      ∑ i, columnCoeff c t u i * hat (columns A t u i) j := by
  simp only [hat,columns_expand,sum_mul,expect_sum_comm,mul_assoc,mul_expect]

omit [NeZero p] in
lemma budget_peak [Nonempty I] {c : I → ℂ} (hc : budget c) (a : I → ℂ) :
    ∃ i, ‖∑ l, c l * a l‖ ≤ ‖a i‖ := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun l => ‖a l‖) univ_nonempty
  refine ⟨i,(norm_sum_le _ _).trans ?_⟩
  calc
    _ ≤ ∑ l, ‖c l‖ * ‖a i‖ := by
      refine sum_le_sum fun l hl => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi l hl) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem public_hit [Nonempty I] (A : I → ZMod p → ZMod p → ℂ)
    {c : ZMod p → I → ℂ} (hc : ∀ y, budget (c y))
    {z : Plane p} {s v u : ZMod p} (hh : both (blend A c) α z s v u) :
    α ≤ ‖hat (shifted (blend A c) z.1 s v) z.2‖ ∧
      ∃ i, α ≤ ‖hat (columns A z.1 u i) z.2‖ := by
  obtain ⟨i,hi⟩ := budget_peak (columns_budget hc z.1 u)
    (fun l => hat (columns A z.1 u l) z.2)
  rw [← columns_fourier] at hi
  exact ⟨hh.1,i,hh.2.trans hi⟩

#print axioms columns_fourier
#print axioms budget_peak
#print axioms public_hit

end Cyclic.Orders.Joint.Crossing
end
