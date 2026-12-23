import OrdersPartnersCompanionPolynomial

noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


variable {H : Type} {t m S : ℕ}

/-- An injective family in the integer grid on which a nonzero
multilinear form vanishes has the same cardinal bound as its image. -/
theorem grid_vanishing (ht : 0 < t) (hm : 0 < m) (A : Finset H)
    (x : H → Fin (t*m) → ℕ) (h : Set.InjOn x A)
    (hb : ∀ a ∈ A, ∀ i, x a i < S) (L : (Fin (m^t) → ℚ) →ₗ[ℚ] ℚ) (hL : L ≠ 0)
    (hz : ∀ a ∈ A, L (fun j => (label t m (x a) j : ℚ)) = 0) :
    A.card ≤ t*S^(t*m-1) := by
  let D := (range S).image (fun i : ℕ => (i : ℚ))
  let e := fun (a : H) (i : Fin (t*m)) => (x a i : ℚ)
  have hd : D.card ≤ S := card_image_le.trans_eq (card_range S)
  have he : Set.InjOn e A := by
    intro a ha b hb' hab
    apply h ha hb'
    funext i
    have hi : (x a i : ℚ) = (x b i : ℚ) := congrFun hab i
    exact_mod_cast hi
  have hzeros := grid_zeros (Nat.mul_pos ht hm) D (Tensor.form L) (Tensor.nonzero hL)
    (Tensor.degree L)
  refine (card_le_card_of_injOn e ?_ he).trans
    (hzeros.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)))
  intro a ha
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,(Tensor.eval_label L (x a)).trans (hz a ha)⟩
  intro i
  exact mem_image_of_mem _ (mem_range.mpr (hb a ha i))

theorem grid_full (ht : 0 < t) (hm : 0 < m) (A : Finset H)
    (x : H → Fin (t*m) → ℕ) (h : Set.InjOn x A)
    (hb : ∀ a ∈ A, ∀ i, x a i < S) (hc : t*S^(t*m-1) < A.card) :
    Submodule.span ℚ ((fun a j => (label t m (x a) j : ℚ)) '' (A : Set H)) = ⊤ := by
  by_contra hne
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  refine hc.not_ge (grid_vanishing ht hm A x h hb L hL ?_)
  exact fun a ha => hker (Submodule.subset_span (Set.mem_image_of_mem _ ha))

theorem grid_rank (ht : 0 < t) (hm : 0 < m) (A : Finset H)
    (x : H → Fin (t*m) → ℕ) (h : Set.InjOn x A)
    (hb : ∀ a ∈ A, ∀ i, x a i < S) (hc : t*S^(t*m-1) < A.card) :
    Module.finrank ℚ (Submodule.span ℚ ((fun a j => (label t m (x a) j : ℚ)) '' (A : Set H))) =
      m^t := by
  rw [grid_full ht hm A x h hb hc,finrank_top,Module.finrank_pi,Fintype.card_fin]

#print axioms grid_vanishing
#print axioms grid_full
#print axioms grid_rank

end Cyclic.Orders.Companion
end
