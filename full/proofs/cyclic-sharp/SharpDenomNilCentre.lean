import SharpDenomNilRadical
import SharpDenomNilAffine

/-! The first radical controls every form indexed by the selected
subspace. One final form on a further subspace costs at most its rank
there plus the codimension already imposed. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]

omit [FiniteDimensional ℚ E] [FiniteDimensional ℚ V] in
theorem vanish_of_basis {W : Submodule ℚ V} (b : FinBasis W)
    (B : V →ₗ[ℚ] BilinForm ℚ E) {x : E} (h : ∀ i y, B (b i).val x y = 0) :
    ∀ z ∈ W, ∀ y, B z x y = 0 := by
  intro z hz y
  have he := congrArg W.subtype (b.sum_repr (⟨z,hz⟩ : W))
  rw [map_sum] at he
  change B (W.subtype ⟨z,hz⟩) x y = 0
  rw [← he,map_sum]
  simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.subtype_apply,
    h,smul_zero,sum_const_zero]

omit [FiniteDimensional ℚ V] in
theorem central_by_one (H : Submodule ℚ E) {W : Submodule ℚ V} (b : FinBasis W)
    (B : V →ₗ[ℚ] BilinForm ℚ E) (hr : codim H ≤ r)
    (hN : ∑ i, rankOn H (B (b i).val) ≤ N) :
    ∃ T : Submodule ℚ E, T ≤ H ∧ codim T ≤ r+N+r*finrank ℚ W ∧
      ∀ x ∈ T, ∀ z ∈ W, ∀ y, B z x y = 0 := by
  obtain ⟨T,ht,hd,h⟩ := central_directions H (fun i => B (b i).val) hr hN
  rw [Fintype.card_fin] at hd
  exact ⟨T,ht,hd,fun x hx => vanish_of_basis b B (h x hx)⟩

theorem one_more (K : Submodule ℚ E) (F : BilinForm ℚ E) :
    ∃ T : Submodule ℚ E, T ≤ K ∧ codim T ≤ 2*codim K+rankOn K F ∧
      ∀ x ∈ T, ∀ y, F x y = 0 := by
  obtain ⟨T,ht,hd,h⟩ := central_directions K (fun _ : Fin 1 => F)
    (le_refl (codim K)) (le_refl _)
  simp only [Fintype.card_fin,Fin.sum_univ_one,mul_one] at hd
  exact ⟨T,ht,by omega,fun x hx => h x hx 0⟩

def centreCost (a b k : ℕ) := a+(a+b)*k+a*(a+b)

/-- All horizontal directions in the final space pair trivially against
the full ambient space for the whole weight-two span and the top form.
The subspace K and the top form need only be chosen after T. -/
theorem central_chain {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hr : r ≤ a*n) (hs : quotientRank I S w ≤ b*n)
    (H : Submodule ℚ E) (B : V →ₗ[ℚ] BilinForm ℚ E)
    (hc : codim H ≤ a*n) (hA : ∀ j, (B (active j)).restrict H = 0)
    (hS : ∀ x ∈ S, rankOn H (B (x-w)) ≤ k*n) :
    ∃ T : Submodule ℚ E, T ≤ H ∧ codim T ≤ centreCost a b k*n^2 ∧
      (∀ x ∈ T, ∀ z ∈ weight I S w, ∀ y, B z x y = 0) ∧
      ∀ K ≤ T, ∀ (F : BilinForm ℚ E) (c u : ℕ),
        codim K ≤ codim T + c*n^2 → rankOn K F ≤ u*n →
        ∃ Tfinal : Submodule ℚ E, Tfinal ≤ K ∧
          codim Tfinal ≤ (2*(centreCost a b k+c)+u)*n^2 ∧
          ∀ x ∈ Tfinal, (∀ z ∈ weight I S w, ∀ y, B z x y = 0) ∧ ∀ y, F x y = 0 := by
  obtain ⟨hd,b₀,_,_,hN⟩ := select_quadratic active hi hr hs H B hA hS
  obtain ⟨T,ht,hdim,h⟩ := central_by_one H b₀ B hc hN
  have he : codim T ≤ centreCost a b k*n^2 := by
    apply hdim.trans
    have h₁ := Nat.mul_le_mul_left a (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have h₂ := Nat.mul_le_mul_left (a*n) hd
    unfold centreCost
    nlinarith only [h₁,h₂]
  refine ⟨T,ht,he,h,?_⟩
  intro K hK F c u hcod hF
  obtain ⟨T',ht',hd',hh⟩ := one_more K F
  refine ⟨T',ht',hd'.trans ?_,fun x hx => ⟨h _ (hK (ht' hx)),hh x hx⟩⟩
  have hu := Nat.mul_le_mul_left u (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  nlinarith only [hu,he,hcod,hF]

#print axioms central_by_one
#print axioms central_chain
end Cyclic.Sharp.Nil
end
