import OrdersAgreement
import OrdersSparseReal

/-! Real agreement gives two inverse estimates with different
dimension and readout guarantees. They do not require one witness
to attain both guarantees simultaneously. -/
noncomputable section
namespace Cyclic.Orders
open Agreement
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem inverse_outputs (h : FaceStep) (s : ℕ) (hs : 2 ≤ s) :
    Goal.Normalized s ∧ Goal.SharpDimension s := by
  apply normalized_and_sharp hs
  intro h₃
  exact to_agreement (sparse_of_face h (s-2+1) 1 (s-2) (by omega) le_rfl (by omega))

theorem Goal.Normalized.explicit {s : ℕ} (h : Goal.Normalized s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨e,c,_,hc,_,hh⟩ := h
  refine ⟨c+e,by omega,?_⟩
  intro N _ δ hδ f hf hu
  have hd := hu.trans (Gowers.U_one_bound s hf)
  have ht := (Control.Period.choose_scale hδ hd).1
  obtain ⟨d,hd',G,hs,hG,a,ha,hm,F,L,_,_,hl,hw,hf',hρ⟩ := hh N δ hδ f hf hu
  refine ⟨d,hd'.trans ?_,G,hs,hG,(G.rationality_iff _).mpr hG.lie_height,
    (G.presentation_iff _).mpr (by simpa using hG.group_height),a,ha,hm rfl,F,L,hl,hw,hf' rfl,
    le_trans ?_ hρ⟩
  · exact mul_le_mul (Nat.cast_le.mpr (by omega)) (pow_le_pow_right₀ ht (by omega))
      (pow_nonneg (zero_le_one.trans ht) _) (Nat.cast_nonneg _)
  · exact pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)

theorem Goal.SharpDimension.explicit {s : ℕ} (h : Goal.SharpDimension s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧
          (∀ x, ‖F x‖ ≤ 1) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨C,B,hC,hB,H⟩ := h.2.1
  refine ⟨C,B,hC,hB,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hs,hG,a,ha,hm,F,L,hL,hb,hl,hw,_,hp⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hs,hG,(G.rationality_iff _).mpr hG.lie_height,
    (G.presentation_iff _).mpr (by simpa using hG.group_height),a,ha,hm,F,L,hL,hb,hl,hw,hp⟩

#print axioms inverse_outputs
#print axioms Goal.Normalized.explicit
#print axioms Goal.SharpDimension.explicit
end Cyclic.Orders
end
