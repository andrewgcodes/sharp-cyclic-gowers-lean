import OrdersMalcev

/-! The lower bound with the external Lie group and its own
one-parameter subgroups, filtration, coordinates and lattice.
The ordered chart is a diffeomorphism. The group law is not
required to have a polynomial expression in the given chart. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped NNReal Manifold ContDiff BigOperators ComplexConjugate
set_option autoImplicit false

theorem traditional_lower (s : ℕ) (hs : 3 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4) :
    ∃ f : Lower.Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], δ ≤ Gowers.U s (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η →
        ∃ R : ℕ, ∀ p [NeZero p], Nat.Prime p → R ≤ p →
        ∀ {d : ℕ} {H E : Type} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
          [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ,E) ∞ H]
          (P : Frame d H), P.step ≤ k →
        ContMDiff 𝓘(ℝ,Vec d) 𝓘(ℝ,E) ∞ P.chart →
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vec d) ∞ P.chart.symm →
        ((∃ b : Module.Basis (Fin d) ℝ (GroupLieAlgebra 𝓘(ℝ,E) H),
            (∀ i, b i = P.tangent i) ∧
            ∀ i j l, Model.RatHeight M (b.repr ⁅b i,b j⁆ l)) ∨
          P.LeftHeight M ∨ P.RightHeight M) →
        ∀ F : H ⧸ P.lattice → ℂ, (∀ x, ‖F x‖ ≤ 1) → P.PullLip L F →
        (∀ g : ℤ → H, (integers.Poly P 0 g ∨ MapsCubes P.layer g) →
          η ≤ ‖𝔼 x, f p x * F (QuotientGroup.mk (g x.val))‖ →
          Lower.scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ)) ∧
        (∀ g : ZMod p → H ⧸ P.lattice, Morphism P.layer P.lattice g →
          η ≤ ‖𝔼 x, f p x * F (g x)‖ →
          Lower.scale (s-2) * Real.logb 2 (2/δ)^(s-2) ≤ (d:ℝ)) := by
  obtain ⟨f,hf,hn,h⟩ := lower s hs hδ hu
  refine ⟨f,hf,hn,fun k M L η he => ?_⟩
  obtain ⟨R,hR⟩ := h k M L η he
  refine ⟨R,?_⟩
  intro p _ hp hr d H E _ _ _ _ _ _ P hk h₁ h₂ hM F hb hl
  have hm : P.Height M := hM.imp (P.height_iff h₁ h₂ M).mpr id
  have hb' : ∀ x, ‖conj (F x)‖ ≤ 1 := fun x => by rw [Complex.norm_conj]; exact hb x
  constructor
  · intro g hg hc
    apply hR p hp hr d (fun x => conj (F (QuotientGroup.mk (g x.val))))
      ⟨H,_,P,hk,hm,fun x => conj (F x),hb',P.conjugate hl,.inl ⟨g,hg,fun _ => rfl⟩⟩
    simpa only [starRingEnd_self_apply] using hc
  · intro g hg hc
    apply hR p hp hr d (fun x => conj (F (g x)))
      ⟨H,_,P,hk,hm,fun x => conj (F x),hb',P.conjugate hl,.inr ⟨g,hg,fun _ => rfl⟩⟩
    simpa only [starRingEnd_self_apply] using hc

#print axioms traditional_lower
end Cyclic.Orders.Nil.Malcev
end
