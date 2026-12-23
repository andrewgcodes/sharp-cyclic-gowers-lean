import OrdersDilationDigits

/-! A dilation is sampled from a short interval, independently
of the letters. For each nontrivial frequency pair there is at
most one exceptional dilation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Dilation
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {p B r M : ℕ} [Fact (Nat.Prime p)] [NeZero B] [NeZero M]

abbrev Seed (p M r : ℕ) := Fin M × Sharp.Grid p r
def mult (a : Fin M) := a.val+1

omit [NeZero M] in
lemma mult_bounds (a : Fin M) : 1 ≤ mult a ∧ mult a ≤ M :=
  ⟨Nat.succ_pos _,a.isLt⟩

omit [NeZero M] in
lemma unique (hM : M < p) {u v : ZMod p} (h : (u,v) ≠ (0,0)) :
    (univ.filter fun a : Fin M => v - mult a*u = 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have h₁ := sub_eq_zero.mp (mem_filter.mp ha).2
  have h₂ := sub_eq_zero.mp (mem_filter.mp hb).2
  have hu : u ≠ 0 := by
    intro he
    apply h
    exact Prod.ext he (h₁.trans (by rw [he,mul_zero]))
  have he := congrArg ZMod.val (mul_right_cancel₀ hu (h₁.symm.trans h₂))
  rw [ZMod.val_natCast_of_lt ((mult_bounds a).2.trans_lt hM),
    ZMod.val_natCast_of_lt ((mult_bounds b).2.trans_lt hM)] at he
  exact Fin.ext (Nat.succ.inj he)

theorem random_frequency (hb : B ≤ p) (hM : M < p)
    {ε : ℝ} (he : 0 ≤ ε) (hn : 1/(B:ℝ)^r ≤ ε^2)
    (u v : ZMod p) (h : (u,v) ≠ (0,0)) :
    (𝔼 s : Seed p M r, ‖bias B s.2 (v - mult s.1*u)‖) ≤ 1/(M:ℝ) + ε := by
  have hl : (𝔼 a : Fin M, if v - mult a*u = 0 then (1:ℝ) else 0) ≤ 1/(M:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast unique hM h) (by positivity)
  rw [← univ_product_univ,expect_product]
  apply le_trans _ (add_le_add hl (le_refl _))
  rw [← Fintype.expect_const (ι:=Fin M) ε,←expect_add_distrib]
  refine expect_le_expect fun a _ => ?_
  split
  · exact (expect_le univ_nonempty (fun T _ => bias_le _ T _)).trans (le_add_of_nonneg_right he)
  next ha => rw [zero_add];exact digits_first hb ha he hn

#print axioms random_frequency
end Cyclic.Orders.Joint.Dilation
end
