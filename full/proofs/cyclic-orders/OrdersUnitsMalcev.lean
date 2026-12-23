import OrdersUnitsMalcevTangent

/-! The external axes and the model generators have the same Lie
coefficients. The height comparison is exact in both directions. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped ContDiff Manifold commutatorElement
set_option autoImplicit false
variable {d : ℕ} {H E : Type} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [ChartedSpace E H]
  (P : Frame d H) (h : P.Law)
  (hf : ContMDiff 𝓘(ℝ,Vec d) 𝓘(ℝ,E) ∞ P.chart)
  (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vec d) ∞ P.chart.symm)

def lieEquiv : (P.model h).Algebra ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,E) H :=
  Transport.differential (E := Vec d) (F := E) (P.iso h) hf hi

theorem lieEquiv_basis (i : Fin d) :
    P.lieEquiv h hf hi ((P.model h).basis i) = P.tangent i := by
  rw [P.tangent_eq hf,Model.basis_eq]
  rfl

theorem lieEquiv_map_basis :
    (P.model h).basis.map (P.lieEquiv h hf hi) = P.tangentBasis hf hi :=
  DFunLike.ext _ _ fun i => by rw [Module.Basis.map_apply,lieEquiv_basis,tangentBasis_apply]

omit [TopologicalSpace H] in
theorem comm_coordinates (i j : Fin d) (s t : ℝ) :
    (P.model h).comm (Nil.axis i s) (Nil.axis j t) =
      P.chart.symm ⁅P.axis i (Multiplicative.ofAdd s),P.axis j (Multiplicative.ofAdd t)⁆ := by
  apply P.chart.injective
  rw [P.chart.apply_symm_apply]
  change P.iso h ((P.model h).ofVec ((P.model h).comm (Nil.axis i s) (Nil.axis j t))) = _
  rw [Model.comm_eq,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
  rw [← P.iso_generator h i,← P.iso_generator h j,commutatorElement_def]
  rfl

variable [LieGroup 𝓘(ℝ,E) ∞ H]

theorem lieEquiv_bracket (x y : (P.model h).Algebra) :
    P.lieEquiv h hf hi ⁅x,y⁆ = ⁅P.lieEquiv h hf hi x,P.lieEquiv h hf hi y⁆ :=
  @Transport.map_bracket (P.model h).Point H (Vec d) E _ _ _ _ _
    (P.model h).instTop (P.model h).instChart _ _ _ (P.iso h) hf hi
    (P.model h).instLieGroup _ _ x y

variable (b : Module.Basis (Fin d) ℝ (GroupLieAlgebra 𝓘(ℝ,E) H))
  (hb : ∀ i, b i = P.tangent i)

include hf hi hb in
theorem lie_coefficient (i j k : Fin d) :
    (P.model h).bracket i j k = b.repr ⁅b i,b j⁆ k := by
  have he : b = (P.model h).basis.map (P.lieEquiv h hf hi) :=
    DFunLike.ext _ _ fun l => by rw [hb,Module.Basis.map_apply,P.lieEquiv_basis]
  rw [Model.bracket_eq_lie,he,Module.Basis.map_apply,Module.Basis.map_apply,
    ← P.lieEquiv_bracket h hf hi,Module.Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

include hf hi hb in
theorem lie_rationality_iff (M : ℕ) : (P.model h).Rationality M ↔
    ∀ i j k, Model.RatHeight M (b.repr ⁅b i,b j⁆ k) := by
  simp only [Model.Rationality,P.lie_coefficient h hf hi b hb]

include h hf hi hb in
theorem mixed_commutator (i j k : Fin d) :
    deriv (fun s : ℝ => deriv (fun t : ℝ =>
      P.chart.symm ⁅P.axis i (Multiplicative.ofAdd s),P.axis j (Multiplicative.ofAdd t)⁆ k) 0) 0 =
      b.repr ⁅b i,b j⁆ k := by
  rw [← P.lie_coefficient h hf hi b hb,Model.bracket]
  simp only [P.comm_coordinates h]

#print axioms lieEquiv_basis
#print axioms lieEquiv_bracket
#print axioms lie_coefficient
#print axioms lie_rationality_iff
#print axioms mixed_commutator
end Cyclic.Orders.Nil.Malcev.Frame
end
