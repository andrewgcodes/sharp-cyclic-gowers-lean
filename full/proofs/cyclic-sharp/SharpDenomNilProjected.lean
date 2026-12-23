import SharpDenomNilCentre

/-! Direct inputs from a horizontal map M, an affine bound after projection
modulo its image, and a rank bound relative to an external frequency. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ E] in
theorem active_codim (M : E →ₗ[ℚ] V) :
    codim M.ker = finrank ℚ M.range := M.quotKerEquivRange.finrank_eq

omit [FiniteDimensional ℚ E] in
/-- Choose a basis of the image among the original columns themselves. -/
theorem active_columns (M : E →ₗ[ℚ] V) (b : Basis ι ℚ E) :
    ∃ a : Fin (finrank ℚ M.range) → V,
      (∀ i, ∃ j, a i = M (b j)) ∧ Submodule.span ℚ (Set.range a) = M.range := by
  have he : Submodule.span ℚ (M '' Set.range b) = M.range := by
    rw [← Submodule.map_span,b.span_eq,Submodule.map_top]
  obtain ⟨B,hB⟩ := generator_basis he
  refine ⟨fun i => (B i).val,?_,?_⟩
  · intro i
    obtain ⟨_,⟨j,rfl⟩,hh⟩ := hB i
    exact ⟨j,hh.symm⟩
  · have hh := congrArg (Submodule.map M.range.subtype) B.span_eq
    rw [Submodule.map_span,Submodule.map_top,
      Submodule.range_subtype] at hh
    rw [← Set.range_comp] at hh
    exact hh

theorem projected_selection (M : E →ₗ[ℚ] V) (e : Basis ι ℚ E)
    (hM : finrank ℚ M.range ≤ a*n) {S : Set V} {w : V} (hw : w ∈ S)
    (U : Submodule ℚ (V ⧸ M.range)) (o : V ⧸ M.range)
    (hu : finrank ℚ U ≤ b*n) (hs : ∀ x ∈ S, M.range.mkQ x - o ∈ U)
    (B : V →ₗ[ℚ] BilinForm ℚ E) (hA : ∀ j, (B (M (e j))).restrict M.ker = 0)
    (η : V) (hS : ∀ x ∈ S, rankOn M.ker (B (x-η)) ≤ k*n) :
    codim M.ker ≤ a*n ∧ finrank ℚ (weight M.range S w) ≤ (a+b)*n ∧
    ∃ β : FinBasis (weight M.range S w),
      (∀ i, (∃ j, (β i).val = M (e j)) ∨ ∃ x ∈ S, (β i).val = x-w) ∧
      (∀ i, rankOn M.ker (B (β i).val) ≤ 2*k*n) ∧
      ∑ i, rankOn M.ker (B (β i).val) ≤ (a+b)*(2*k)*n^2 := by
  obtain ⟨v,hv,hspan⟩ := active_columns M e
  have h₁ := (quotientRank_of_affine hw hs).trans hu
  have h₂ (i) : (B (v i)).restrict M.ker = 0 := by
    obtain ⟨j,hj⟩ := hv i
    rw [hj,hA]
  have h₃ (x) (hx : x ∈ S) : rankOn M.ker (B (x-w)) ≤ 2*k*n :=
    (reanchor M.ker B hw η hS x hx).trans_eq (Nat.mul_assoc _ _ _).symm
  obtain ⟨hd,β,hβ,hr,hN⟩ := select_quadratic v hspan hM h₁ M.ker B h₂ h₃
  refine ⟨(active_codim M).le.trans hM,hd,β,fun i => ?_,hr,hN⟩
  rcases hβ i with ⟨j,he⟩|h
  · exact Or.inl (he ▸ hv j)
  · exact Or.inr h

#print axioms projected_selection
end Cyclic.Sharp.Nil
end
