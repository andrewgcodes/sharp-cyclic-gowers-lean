import SharpDenomNilSelect
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! The affine character is one possible extra direction and need not
have small rank. A zero top character does not by itself make the
anchor redundant. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup V] [Module ℚ V] [AddCommGroup Z] [Module ℚ Z]

def lifted (Z : Type) [AddCommGroup Z] [Module ℚ Z] (W : Submodule ℚ V) :=
  W.map (LinearMap.inl ℚ V Z)

def star (W : Submodule ℚ V) (w : V) (χ : Z) : Submodule ℚ (V × Z) :=
  lifted Z W ⊔ Submodule.span ℚ {(w,χ)}

theorem mem_lifted {W : Submodule ℚ V} {v : V} {z : Z} :
    (v,z) ∈ lifted Z W ↔ v ∈ W ∧ z = 0 := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [LinearMap.inl_apply,Prod.mk.injEq] at he
    exact ⟨he.1 ▸ hy,he.2.symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨v,h,rfl⟩

theorem star_eq_lifted (W : Submodule ℚ V) (w : V) (χ : Z) :
    star W w χ = lifted Z W ↔ w ∈ W ∧ χ = 0 := by
  rw [star,sup_eq_left,Submodule.span_singleton_le_iff_mem,mem_lifted]

theorem star_zero (W : Submodule ℚ V) (w : V) :
    star W w (0:Z) = lifted Z (W ⊔ Submodule.span ℚ {w}) := by
  rw [star,lifted,lifted,Submodule.map_sup,Submodule.map_span,Set.image_singleton,
    LinearMap.inl_apply]

theorem mem_star {W : Submodule ℚ V} {w x : V} (χ : Z) (h : x-w ∈ W) :
    (x,χ) ∈ star W w χ := by
  have hu : (x-w,(0:Z)) ∈ lifted Z W := mem_lifted.mpr ⟨h,rfl⟩
  apply Submodule.mem_sup.mpr
  exact ⟨_,hu,_,Submodule.subset_span (Set.mem_singleton (w,χ)),by simp⟩

theorem captured {I : Submodule ℚ V} {S : Set V} {w x : V} (χ : Z) (hx : x ∈ S) :
    (x,χ) ∈ star (weight I S w) w χ := by
  apply mem_star
  apply Submodule.mem_sup_right
  exact Submodule.subset_span ⟨x,hx,rfl⟩

theorem lifted_dimension (Z : Type) [AddCommGroup Z] [Module ℚ Z] (W : Submodule ℚ V) :
    finrank ℚ (lifted Z W) = finrank ℚ W := by
  rw [lifted,← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  exact LinearMap.inl_injective.comp W.subtype_injective

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ Z]

theorem star_dimension (W : Submodule ℚ V) (w : V) (χ : Z) :
    finrank ℚ (star W w χ) = finrank ℚ W + if w ∈ W ∧ χ = 0 then 0 else 1 := by
  split
  next h => rw [(star_eq_lifted W w χ).mpr h,lifted_dimension,add_zero]
  next h =>
    have hx : (w,χ) ∉ lifted Z W := fun he => h (mem_lifted.mp he)
    rw [star,Submodule.finrank_sup_span_singleton hx,lifted_dimension]

theorem star_bound (W : Submodule ℚ V) (w : V) (χ : Z) :
    finrank ℚ (star W w χ) ≤ finrank ℚ W + 1 := by
  rw [star_dimension]
  split <;> omega

def affineList {W : Submodule ℚ V} (B : FinBasis W) (w : V) (χ : Z) :
    Option (Fin (finrank ℚ W)) → V × Z
  | none => (w,χ)
  | some i => ((B i).val,0)

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ Z] in
theorem affine_span {W : Submodule ℚ V} (B : FinBasis W) (w : V) (χ : Z) :
    Submodule.span ℚ (Set.range (affineList B w χ)) = star W w χ := by
  let F : W →ₗ[ℚ] V × Z := (LinearMap.inl ℚ V Z).comp W.subtype
  have h₁ : Submodule.span ℚ (F '' Set.range B) = lifted Z W := by
    rw [← Submodule.map_span,B.span_eq,Submodule.map_top]
    exact (LinearMap.range_comp W.subtype (LinearMap.inl ℚ V Z)).trans
      (by rw [Submodule.range_subtype]; rfl)
  have h₂ : Set.range (affineList B w χ) = (F '' Set.range B) ∪ {(w,χ)} := by
    ext x
    constructor
    · rintro ⟨(_|i),rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨_,Set.mem_range_self i,rfl⟩
    · rintro (⟨_,⟨i,rfl⟩,rfl⟩|h)
      · exact ⟨some i,rfl⟩
      · exact ⟨none,(Set.mem_singleton_iff.mp h).symm⟩
  rw [h₂,Submodule.span_union,h₁,star]

theorem affine_independent_iff {W : Submodule ℚ V} (B : FinBasis W) (w : V) (χ : Z) :
    LinearIndependent ℚ (affineList B w χ) ↔ ¬(w ∈ W ∧ χ = 0) := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,affine_span,star_dimension,
    Fintype.card_option,Fintype.card_fin]
  split <;> simp_all

#print axioms captured
#print axioms star_dimension
#print axioms star_zero
#print axioms affine_independent_iff
end Cyclic.Sharp.Nil
end
