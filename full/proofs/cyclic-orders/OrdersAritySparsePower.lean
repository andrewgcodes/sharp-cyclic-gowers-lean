import OrdersArityDisk

/-! A sparse set of successful comparisons gives
one common nonzero power with positive real mean. Only the
full mean is taken, so the success set need not be observable. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {n j : ℕ} {z : ℂ}


variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {Z : Ω → ℂ} {ρ : ℝ}

lemma diskSum_mean (hz : ∀ x, ‖Z x‖ ≤ 1) (hρ : 0 ≤ ρ)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ n → (𝔼 x, (Z x^j).re) ≤ ρ) :
    (𝔼 x, ‖diskSum n (Z x)‖^2) ≤ (n:ℝ)+(n:ℝ)^2*ρ := by
  induction n with
  | zero => simp [diskSum]
  | succ n ih =>
    have he := ih (fun j hj h => hc j hj (Nat.le_succ_of_le h))
    have hs : (𝔼 x, ∑ j ∈ range n, (Z x^(j+1)).re) ≤ (n:ℝ)*ρ := by
      rw [expect_sum_comm]
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        sum_le_sum (s:=range n) (fun j hj => hc (j+1) (by omega)
          (Nat.succ_le_succ (mem_range.mp hj).le))
    refine (expect_le_expect (fun x _ => diskSum_step (hz x) n)).trans ?_
    rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← mul_expect,Nat.cast_succ]
    linarith only [he,hs,hρ]

theorem sparse_power (hz : ∀ x, ‖Z x‖ ≤ 1) (hn : 0 < n)
    (hρ : 0 < ρ) (hlen : 8 ≤ ρ*n) (S : Ω → Prop) (hs : ρ ≤ Cube.pr S)
    (hc : ∀ x, S x → (n:ℝ)*‖Z x-1‖ ≤ 1/2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ ρ/16 ≤ 𝔼 x, (Z x^j).re := by
  by_contra! hu
  have hh := diskSum_mean (n:=n) hz (by positivity : 0 ≤ ρ/16)
    (fun j hj h => (hu j hj h).le)
  have hl : ρ*((n:ℝ)^2/4) ≤ 𝔼 x, ‖diskSum n (Z x)‖^2 := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^2/4)).trans ?_
    rw [Gowers.pr_expect,expect_mul]
    refine expect_le_expect fun x _ => ?_
    by_cases hx : S x
    · rw [if_pos hx,one_mul]
      exact diskSum_peak (hz x) (hc x hx)
    rw [if_neg hx,zero_mul]
    exact sq_nonneg _
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  linarith only [hh,hl,hp,mul_le_mul_of_nonneg_right hlen hp.le]

#print axioms diskSum_mean
#print axioms sparse_power

end Cyclic.Orders.Joint.Arity
end
