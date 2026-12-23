import SharpShortCornerBound

/-! Uniform corner-test estimate for transfer from a bounded family of
degree-three nilmanifold tests. The error can be fixed before the group
order or polynomial orbit, as can the coefficient of the uniformity norm. -/

noncomputable section
namespace Cyclic.Sharp
open Coord Finset Corner
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

theorem corner_test_group {d : ℕ} (G : Model d) (Ψ : C(G.Space,ℂ)) (ε : ℝ)
    (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (g : H → Vec d), G.Polynomial g → ∀ r : H → ℂ, (∀ x, ‖r x‖ ≤ 1) →
      ‖𝔼 x, r x * conj (Ψ (G.project (g x)))‖ ≤ ε + L*Gowers.U 4 r := by
  obtain ⟨f,hf,happrox⟩ := approximation G Ψ ε he
  obtain ⟨L,hL,hm⟩ := hf.bound
  refine ⟨L,hL,?_⟩
  intro H _ _ g hg r hr
  let F := fun q : G.fourCubes => conj (Ψ (q.val ∅))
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
  apply expect_le univ_nonempty
  intro x _
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hr x)).trans (happrox _)

theorem corner_test {d : ℕ} (G : Model d) (Ψ : C(G.Space,ℂ)) (ε : ℝ)
    (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (p : ℕ) [NeZero p] (g : ZMod p → Vec d),
      G.Polynomial g → ∀ r : ZMod p → ℂ, (∀ x, ‖r x‖ ≤ 1) →
      ‖𝔼 x, r x * conj (Ψ (G.project (g x)))‖ ≤ ε + L*Gowers.U 4 r := by
  obtain ⟨L,hL,h⟩ := corner_test_group G Ψ ε he
  exact ⟨L,hL,fun _ _ => h⟩

#print axioms corner_test_group
#print axioms corner_test
end Cyclic.Sharp
end
