import SharpDenomNilProjected
import SharpDenomNilMatrix
import SharpDenomSparse

/-! From actual low-rank differences to a simultaneous sparse rational
presentation. The extra top form is unrestricted. The separate
central_chain theorem bounds the two successive radical restrictions. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
variable [Fintype κ]

open Sparse.Shift (dim)

/-- Use any passive coordinate lifts u. The chosen basis consists of
actual active columns or differences from w. Its forms can be made
triangular in the same coordinates and given one common finite cover. -/
theorem basis_sparse {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hn : 1 ≤ n) (hr : r ≤ a*n) (hs : quotientRank I S w ≤ b*n)
    (H : Submodule ℚ E) (B : V →ₗ[ℚ] BilinForm ℚ E)
    (hA : ∀ j, (B (active j)).restrict H = 0)
    (hS : ∀ x ∈ S, rankOn H (B (x-w)) ≤ k*n)
    (halt : ∀ z, (B z).IsAlt)
    (u : κ → H) (hk : Fintype.card κ ≤ a*n^2) (top : Matrix κ κ ℚ) :
    ∃ β : FinBasis (weight I S w),
      (∀ i, (β i).val ∈ Set.range active ∨ ∃ x ∈ S, (β i).val = x-w) ∧
      (∑ i, rankOn H (B (β i).val) ≤ (a+b)*k*n^2) ∧
      ∃ C : Option (Fin (finrank ℚ (weight I S w))) → Matrix κ κ ℚ,
        C none = top ∧ Compatible H B β u C ∧
        (∀ i j k, C (some i) j k ≠ 0 → Fintype.equivFin κ j < Fintype.equivFin κ k) ∧
        (∑ i, (C i - (C i)ᵀ).rank ≤ (a+(a+b)*k)*n^2) ∧
        Nonempty (Sparse.Data C (fun i => (C i - (C i)ᵀ).rank)) ∧
        dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ shiftCost a b k*n^2 := by
  obtain ⟨β,hβ,_,hN,h⟩ := basis_dimension active hi hn hr hs H B hA hS u hk
  obtain ⟨C,ht,hc,ht'⟩ := compatible_exists H B β u halt top
  obtain ⟨hsum,hd⟩ := h C hc
  exact ⟨β,hβ,hN,C,ht,hc,ht',hsum,Sparse.sparse _ _ (fun _ => le_rfl),hd⟩

omit [FiniteDimensional ℚ V] in
/-- A linear constraint on the retained modes can be checked on the
actual anchor, active columns, and differences. -/
theorem star_test {Z F : Type} [AddCommGroup Z] [Module ℚ Z] [AddCommGroup F] [Module ℚ F]
    {I : Submodule ℚ V} {S : Set V} {w : V} {χ : Z}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (T : (V × Z) →ₗ[ℚ] F) :
    star (weight I S w) w χ ≤ T.ker ↔
      (∀ j, T (active j,0) = 0) ∧ (∀ x ∈ S, T (x-w,0) = 0) ∧ T (w,χ) = 0 := by
  rw [star,sup_le_iff,Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker,
    lifted,Submodule.map_le_iff_le_comap,weight,sup_le_iff,← hi,
    Submodule.span_le,Submodule.span_le]
  constructor
  · rintro ⟨⟨ha,hs⟩,ht⟩
    exact ⟨fun j => ha (Set.mem_range_self j),fun x hx => hs ⟨x,hx,rfl⟩,ht⟩
  · rintro ⟨ha,hs,ht⟩
    refine ⟨⟨?_,?_⟩,ht⟩
    · rintro _ ⟨i,rfl⟩
      exact ha i
    · rintro _ ⟨x,hx,rfl⟩
      exact hs x hx

#print axioms basis_sparse
#print axioms star_test
#print axioms central_chain
#print axioms rank_to_dimension
end Cyclic.Sharp.Nil
end
