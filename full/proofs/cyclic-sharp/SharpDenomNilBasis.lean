import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith

/-! The retained weight-two space is spanned by active columns and
actual differences from a chosen anchor. No ambient basis change
or arbitrary linear combination is used in choosing its generators. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [AddCommGroup F] [Module ℚ F]

def differences (S : Set V) (w : V) := (fun x => x-w) '' S

def weight (I : Submodule ℚ V) (S : Set V) (w : V) : Submodule ℚ V :=
  I ⊔ Submodule.span ℚ (differences S w)

def quotientRank (I : Submodule ℚ V) (S : Set V) (w : V) :=
  finrank ℚ (Submodule.span ℚ (I.mkQ '' differences S w))

abbrev FinBasis (W : Submodule ℚ V) := Basis (Fin (finrank ℚ W)) ℚ W

theorem finrank_map_ker (U : Submodule ℚ V) (f : V →ₗ[ℚ] F) :
    finrank ℚ (U.map f) + finrank ℚ (U ⊓ f.ker : Submodule ℚ V) = finrank ℚ U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_subtype] at h
  exact h

theorem weight_dimension (I : Submodule ℚ V) (S : Set V) (w : V) :
    finrank ℚ (weight I S w) = finrank ℚ I + quotientRank I S w := by
  have h : I.map I.mkQ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact (Submodule.Quotient.mk_eq_zero I).mpr hy
  have he := finrank_map_ker (weight I S w) I.mkQ
  rw [I.ker_mkQ,inf_eq_right.mpr (show I ≤ weight I S w from le_sup_left),
    weight,Submodule.map_sup,h,bot_sup_eq,Submodule.map_span] at he
  exact he.symm.trans (Nat.add_comm _ _)

theorem quotientRank_le {I : Submodule ℚ V} {S : Set V} {w : V} (hw : w ∈ S) :
    quotientRank I S w ≤ finrank ℚ (Submodule.span ℚ (I.mkQ '' S)) := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [map_sub]
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ hx))
    (Submodule.subset_span (Set.mem_image_of_mem _ hw))

theorem quotientRank_of_affine {I : Submodule ℚ V} {S : Set V} {w : V}
    {U : Submodule ℚ (V ⧸ I)} {o : V ⧸ I} (hw : w ∈ S)
    (hs : ∀ x ∈ S, I.mkQ x - o ∈ U) : quotientRank I S w ≤ finrank ℚ U := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [map_sub]
  change I.mkQ x - I.mkQ w ∈ U
  simpa only [sub_sub_sub_cancel_right] using U.sub_mem (hs _ hx) (hs _ hw)

theorem generator_basis {W : Submodule ℚ V} {S : Set V} (h : Submodule.span ℚ S = W) :
    ∃ b : FinBasis W, ∀ i, (b i).val ∈ S := by
  have hs : S ⊆ Set.range W.subtype := by
    intro x hx
    have hw : x ∈ W := h ▸ Submodule.subset_span hx
    exact ⟨⟨x,hw⟩,rfl⟩
  have ht : ⊤ ≤ Submodule.span ℚ (W.subtype ⁻¹' S) := by
    apply le_of_eq
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span,
      Set.image_preimage_eq_of_subset hs,h]
  let b := Basis.ofSpan ht
  let := b.linearIndependent.finite
  let := Fintype.ofFinite (↑((linearIndepOn_empty ℚ (@id W)).extend (Set.empty_subset (W.subtype ⁻¹' S))))
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  refine ⟨b.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset ht (Set.mem_range_self _)

/-- Membership is in the supplied column set, even if it is dependent. -/
theorem weight_basis {I : Submodule ℚ V} (S : Set V) (w : V) {A : Set V}
    (hi : Submodule.span ℚ A = I) :
    ∃ B : FinBasis (weight I S w), ∀ i,
      (B i).val ∈ A ∨ ∃ x ∈ S, (B i).val = x-w := by
  have h : Submodule.span ℚ (A ∪ differences S w) = weight I S w := by
    rw [Submodule.span_union,hi,weight]
  obtain ⟨B,hB⟩ := generator_basis h
  refine ⟨B,fun i => ?_⟩
  rcases hB i with hi|⟨x,hx,he⟩
  · exact Or.inl hi
  · exact Or.inr ⟨x,hx,he.symm⟩

omit [FiniteDimensional ℚ V] in
theorem active_dimension {I : Submodule ℚ V} (active : Fin r → V)
    (hi : Submodule.span ℚ (Set.range active) = I) :
    finrank ℚ I ≤ r := by
  rw [← hi]
  exact (finrank_range_le_card (R := ℚ) active).trans_eq (Fintype.card_fin _)

theorem weight_bound {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hs : quotientRank I S w ≤ s) :
    finrank ℚ (weight I S w) ≤ r+s := by
  rw [weight_dimension]
  exact Nat.add_le_add (active_dimension active hi) hs

#print axioms weight_dimension
#print axioms weight_basis
#print axioms weight_bound
end Cyclic.Sharp.Nil
end
