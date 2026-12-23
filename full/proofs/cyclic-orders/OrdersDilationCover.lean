import OrdersDilationError

/-! The loss in the failure probability depends on the density
of the requested fibre, with no dependence on the ambient modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Dilation
open Finset Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {p B r M : ℕ} [Fact (Nat.Prime p)] [NeZero B] [NeZero M]

def Covers (S : ZMod p → Prop) (B : ℕ) (s : Seed p M r) :=
  ∀ z : ZMod p, ∃ (c : Strings B r) (a b u v : ZMod p),
    S a ∧ S b ∧ S u ∧ S v ∧ code s.2 c = u-v ∧ z = (a-b)+ mult s.1 * code s.2 c

omit [NeZero M] in
theorem of_error (S : ZMod p → Prop) (s : Seed p M r) (h : error S B s < pr S ^ 4) :
    Covers S B s := by
  intro z
  have hs : signal S B s z ≠ 0 := by
    intro he
    have ht := (uniform_error S B s z).trans_lt h
    rw [he,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Cube.pr_range _).1 _)] at ht
    exact lt_irrefl _ ht
  have hn : ∃ c : Strings B r, autocorr (gate S) (z-mult s.1*code s.2 c) *
      autocorr (gate S) (code s.2 c) ≠ 0 := by
    by_contra! hn
    apply hs
    unfold signal
    simp_rw [hn]
    simp
  obtain ⟨c,hc⟩ := hn
  obtain ⟨a,b,ha,hb,he⟩ := support S _ (left_ne_zero_of_mul hc)
  obtain ⟨u,v,hu,hv,hf⟩ := support S _ (right_ne_zero_of_mul hc)
  exact ⟨c,a,b,u,v,ha,hb,hu,hv,hf.symm,by rw [he,sub_add_cancel]⟩

theorem failure (S : ZMod p → Prop) (hb : B ≤ p) (hM : M < p)
    {ε : ℝ} (he : 0 ≤ ε) (hn : 1/(B:ℝ)^r ≤ ε^2) (hs : 0 < pr S) :
    pr (fun s : Seed p M r => ¬ Covers S B s) * pr S ^ 2 ≤ 1/(M:ℝ) + ε := by
  apply le_of_mul_le_mul_right _ (pow_pos hs 2)
  rw [mul_assoc,← pow_add,mul_comm (1/(M:ℝ)+ε)]
  apply le_trans _ (mean_error S hb hM he hn)
  rw [pr_expect,expect_mul]
  refine expect_le_expect fun s _ => ?_
  split
  next h => rw [one_mul]; exact not_lt.mp (mt (of_error S s) h)
  rw [zero_mul]
  exact error_nn _ _ _

#print axioms failure
end Cyclic.Orders.Joint.Dilation
end
