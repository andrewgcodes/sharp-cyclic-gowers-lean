import OrdersDescentCornerBound

/-! Uniform corner-test estimate for transfer from a bounded family of
nilmanifold tests of arbitrary finite step. The error is weighted by
the mean absolute value, so the residual need not be bounded. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Corner
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

theorem corner_test_group {d : ℕ} (G : Model d) (Ψ : C(G.Space,ℂ)) (ε : ℝ)
    (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (g : H → Vec d), G.Polynomial g → ∀ r : H → ℂ,
      ‖𝔼 x, r x * conj (Ψ (G.project (g x)))‖ ≤ ε * (𝔼 x, ‖r x‖) + L * Gowers.U (G.step+1) r := by
  obtain ⟨f,hf,happrox⟩ := approximation G Ψ ε he
  obtain ⟨L,hL,hm⟩ := hf.bound
  refine ⟨L,hL,?_⟩
  intro H _ _ g hg r
  let F := fun q : G.cubes (G.step+1) => conj (Ψ (q.val ∅))
  have hbase : pairing F hg r = 𝔼 x, r x * conj (Ψ (G.project (g x))) := by
    simp only [pairing,F,orbit_base,Fintype.expect_const]
  rw [← hbase]
  refine (norm_le_norm_sub_add _ (pairing f hg r)).trans (add_le_add ?_ (hm hg r))
  unfold pairing
  rw [← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro h _
  rw [← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  rw [← mul_sub, norm_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (happrox _) (norm_nonneg _)

theorem corner_test {d : ℕ} (G : Model d) (Ψ : C(G.Space,ℂ)) (ε : ℝ)
    (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {p : ℕ} [NeZero p] (g : ZMod p → Vec d),
      G.Polynomial g → ∀ r : ZMod p → ℂ,
      ‖𝔼 x, r x * conj (Ψ (G.project (g x)))‖ ≤ ε * (𝔼 x, ‖r x‖) + L * Gowers.U (G.step+1) r := by
  obtain ⟨L,hL,h⟩ := corner_test_group G Ψ ε he
  refine ⟨L,hL,?_⟩
  intro p _ g hg r
  exact h g hg r

#print axioms corner_test_group
#print axioms corner_test
end Cyclic.Orders.Nil
end
