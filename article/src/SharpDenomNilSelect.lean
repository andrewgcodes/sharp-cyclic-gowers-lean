import SharpDenomNilBasis

/-! Restriction ranks and a choice of genuine labels with controlled
total rank. The bound on differences from an external centre transfers
to differences from an actual anchor. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

def rankOn (H : Submodule ℚ E) (B : BilinForm ℚ E) :=
  finrank ℚ (LinearMap.range (B.restrict H))

theorem rankOn_sub (H : Submodule ℚ E) (A B : BilinForm ℚ E) :
    rankOn H (A-B) ≤ rankOn H A + rankOn H B := by
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (A.restrict H)) (LinearMap.range (B.restrict H)))
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  have hA : (A.restrict H) x ∈ LinearMap.range (A.restrict H) ⊔ LinearMap.range (B.restrict H) :=
    Submodule.mem_sup_left (LinearMap.mem_range_self _ x)
  have hB : (B.restrict H) x ∈ LinearMap.range (A.restrict H) ⊔ LinearMap.range (B.restrict H) :=
    Submodule.mem_sup_right (LinearMap.mem_range_self _ x)
  exact Submodule.sub_mem _ hA hB

omit [FiniteDimensional ℚ V] in
theorem reanchor (H : Submodule ℚ E) (B : V →ₗ[ℚ] BilinForm ℚ E)
    {S : Set V} {w : V} (hw : w ∈ S) (η : V)
    (h : ∀ x ∈ S, rankOn H (B (x-η)) ≤ k) :
    ∀ x ∈ S, rankOn H (B (x-w)) ≤ 2*k := by
  intro x hx
  rw [← sub_sub_sub_cancel_right x w η,map_sub,two_mul]
  exact (rankOn_sub H _ _).trans (Nat.add_le_add (h x hx) (h w hw))

theorem basis_cost {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hs : quotientRank I S w ≤ s)
    (cost : V → ℕ) (hA : ∀ j, cost (active j) ≤ k) (hS : ∀ x ∈ S, cost (x-w) ≤ k) :
    ∃ B : FinBasis (weight I S w),
      (∀ i, (B i).val ∈ Set.range active ∨ ∃ x ∈ S, (B i).val = x-w) ∧
      (∀ i, cost (B i).val ≤ k) ∧ ∑ i, cost (B i).val ≤ (r+s)*k := by
  obtain ⟨B,hB⟩ := weight_basis S w hi
  have h (i) : cost (B i).val ≤ k := by
    rcases hB i with ⟨j,hj⟩|⟨x,hx,he⟩
    · rw [← hj]
      exact hA j
    · rw [he]
      exact hS x hx
  refine ⟨B,hB,h,?_⟩
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (weight_bound active hi hs)

omit [FiniteDimensional ℚ E] in
theorem select_basis {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hs : quotientRank I S w ≤ s)
    (H : Submodule ℚ E) (B : V →ₗ[ℚ] BilinForm ℚ E)
    (hA : ∀ j, (B (active j)).restrict H = 0)
    (hS : ∀ x ∈ S, rankOn H (B (x-w)) ≤ k) :
    finrank ℚ (weight I S w) ≤ r+s ∧
    ∃ b : FinBasis (weight I S w),
      (∀ i, (b i).val ∈ Set.range active ∨ ∃ x ∈ S, (b i).val = x-w) ∧
      (∀ i, rankOn H (B (b i).val) ≤ k) ∧
      ∑ i, rankOn H (B (b i).val) ≤ (r+s)*k := by
  refine ⟨weight_bound active hi hs,basis_cost active hi hs (fun x => rankOn H (B x)) ?_ hS⟩
  intro j
  rw [rankOn,hA]
  change finrank ℚ (LinearMap.range (0 : H →ₗ[ℚ] Module.Dual ℚ H)) ≤ k
  rw [LinearMap.range_zero,finrank_bot]
  exact Nat.zero_le _

omit [FiniteDimensional ℚ E] in
theorem select_quadratic {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hr : r ≤ a*n) (hs : quotientRank I S w ≤ b*n)
    (H : Submodule ℚ E) (B : V →ₗ[ℚ] BilinForm ℚ E)
    (hA : ∀ j, (B (active j)).restrict H = 0)
    (hS : ∀ x ∈ S, rankOn H (B (x-w)) ≤ k*n) :
    finrank ℚ (weight I S w) ≤ (a+b)*n ∧
    ∃ B₀ : FinBasis (weight I S w),
      (∀ i, (B₀ i).val ∈ Set.range active ∨ ∃ x ∈ S, (B₀ i).val = x-w) ∧
      (∀ i, rankOn H (B (B₀ i).val) ≤ k*n) ∧
      ∑ i, rankOn H (B (B₀ i).val) ≤ (a+b)*k*n^2 := by
  obtain ⟨hd,B₀,hB,hk,ht⟩ := select_basis active hi hs H B hA hS
  have h : r+b*n ≤ (a+b)*n := by rw [add_mul]; omega
  exact ⟨hd.trans h,B₀,hB,hk,ht.trans ((Nat.mul_le_mul_right _ h).trans_eq (by ring))⟩

#print axioms reanchor
#print axioms select_quadratic
end Cyclic.Sharp.Nil
end
