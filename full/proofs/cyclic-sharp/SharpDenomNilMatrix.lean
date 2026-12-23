import SharpDenomNilSelect
import SharpDenomNilDimension

/-! Passage from ranks of restricted rational forms to the actual
integer-indexed blocks used in the sparse shift model. No independence
of the passive lifts is needed. -/

noncomputable section
namespace Cyclic.Sharp.Nil
open Module Finset
open LinearMap (BilinForm)
open scoped Classical Matrix
set_option autoImplicit false

variable {V E Z F ι κ : Type} {r s m n a b k N : ℕ}


variable [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
variable [AddCommGroup V] [Module ℚ V] [Fintype κ]

open Sparse.Shift (dim)

/-- The rank of a pullback is bounded by the rank of the form. -/
theorem pullback_rank (H : Submodule ℚ E) (B : BilinForm ℚ E) (u : κ → H)
    (M : Matrix κ κ ℚ) (h : ∀ j k, M j k = B (u j) (u k)) :
    M.rank ≤ rankOn H B := by
  let F : Dual ℚ H →ₗ[ℚ] (κ → ℚ) :=
    { toFun := fun f j => f (u j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [Matrix.rank_eq_finrank_span_row]
  apply le_trans _ (Submodule.finrank_map_le F (LinearMap.range (B.restrict H)))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.mem_map.mpr ⟨(B.restrict H) (u j), LinearMap.mem_range_self _ _,
    funext (fun k => (h j k).symm)⟩

def Compatible {W : Submodule ℚ V} (H : Submodule ℚ E)
    (B : V →ₗ[ℚ] BilinForm ℚ E) (β : FinBasis W) (u : κ → H)
    (C : Option (Fin (finrank ℚ W)) → Matrix κ κ ℚ) : Prop :=
  ∀ i j k, (C (some i) - (C (some i))ᵀ) j k = B (β i).val (u j) (u k)

theorem compatible_sum {W : Submodule ℚ V} {H : Submodule ℚ E}
    {B : V →ₗ[ℚ] BilinForm ℚ E} {β : FinBasis W} {u : κ → H}
    {C : Option (Fin (finrank ℚ W)) → Matrix κ κ ℚ}
    (h : Compatible H B β u C) (hs : ∑ i, rankOn H (B (β i).val) ≤ N) :
    ∑ i, (C i - (C i)ᵀ).rank ≤ Fintype.card κ + N :=
  option_rank_sum C ((sum_le_sum (fun i _ => pullback_rank H _ u _ (h i))).trans hs)

omit [FiniteDimensional ℚ E] in
/-- Every skew matrix has a rational triangular cross term. -/
theorem triangular (B : BilinForm ℚ E) (h : B.IsAlt) (u : κ → E) :
    ∃ C : Matrix κ κ ℚ, (∀ j k, (C-Cᵀ) j k = B (u j) (u k)) ∧
      ∀ j k, C j k ≠ 0 → Fintype.equivFin κ j < Fintype.equivFin κ k := by
  let e := Fintype.equivFin κ
  let C := Matrix.of (fun j k => if e j < e k then B (u j) (u k) else 0)
  refine ⟨C,?_,?_⟩
  · intro j k
    simp only [C,Matrix.sub_apply,Matrix.of_apply,Matrix.transpose_apply]
    rcases lt_trichotomy (e j) (e k) with hj|hj|hj
    · rw [if_pos hj,if_neg hj.not_gt,sub_zero]
    · obtain rfl := e.injective hj
      simp [h.self_eq_zero]
    · rw [if_neg hj.not_gt,if_pos hj,zero_sub,h.neg_eq]
  · intro j k hne
    by_contra hn
    exact hne (if_neg hn)

omit [FiniteDimensional ℚ E] in
theorem compatible_exists {W : Submodule ℚ V} (H : Submodule ℚ E)
    (B : V →ₗ[ℚ] BilinForm ℚ E) (β : FinBasis W) (u : κ → H)
    (halt : ∀ z, (B z).IsAlt) (top : Matrix κ κ ℚ) :
    ∃ C : Option (Fin (finrank ℚ W)) → Matrix κ κ ℚ,
      C none = top ∧ Compatible H B β u C ∧
      ∀ i j k, C (some i) j k ≠ 0 → Fintype.equivFin κ j < Fintype.equivFin κ k := by
  choose A hA ht using fun i => triangular (B (β i).val) (halt _) (fun j => (u j).val)
  exact ⟨fun i => i.elim top A,rfl,hA,ht⟩

def shiftCost (a b k : ℕ) :=
  let z := a+b+k
  let A := z+z^2+1
  6*A+2*A^2

variable [FiniteDimensional ℚ V]

theorem basis_dimension {I : Submodule ℚ V} {S : Set V} {w : V}
    (active : Fin r → V) (hi : Submodule.span ℚ (Set.range active) = I)
    (hn : 1 ≤ n) (hr : r ≤ a*n) (hs : quotientRank I S w ≤ b*n)
    (H : Submodule ℚ E) (B : V →ₗ[ℚ] BilinForm ℚ E)
    (hA : ∀ j, (B (active j)).restrict H = 0)
    (hS : ∀ x ∈ S, rankOn H (B (x-w)) ≤ k*n)
    (u : κ → H) (hk : Fintype.card κ ≤ a*n^2) :
    ∃ β : FinBasis (weight I S w),
      (∀ i, (β i).val ∈ Set.range active ∨ ∃ x ∈ S, (β i).val = x-w) ∧
      (∀ i, rankOn H (B (β i).val) ≤ k*n) ∧
      (∑ i, rankOn H (B (β i).val) ≤ (a+b)*k*n^2) ∧
      ∀ C : Option (Fin (finrank ℚ (weight I S w))) → Matrix κ κ ℚ,
        Compatible H B β u C →
        (∑ i, (C i - (C i)ᵀ).rank ≤ (a+(a+b)*k)*n^2) ∧
        dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ shiftCost a b k*n^2 := by
  obtain ⟨hd,β,hβ,he,hm⟩ := select_quadratic active hi hr hs H B hA hS
  refine ⟨β,hβ,he,hm,?_⟩
  intro C hc
  constructor
  · rw [add_mul]
    exact (compatible_sum hc hm).trans (Nat.add_le_add_right hk _)
  · have ha : a ≤ a+b+k := by omega
    apply option_dimension (a := a+b+k) C r hn (hr.trans (Nat.mul_le_mul_right _ ha))
      (hk.trans (Nat.mul_le_mul_right _ ha))
    · rw [Fintype.card_fin]
      exact hd.trans (Nat.mul_le_mul_right _ (by omega))
    · intro i
      exact (pullback_rank H _ u _ (hc i)).trans
        ((he i).trans (Nat.mul_le_mul_right _ (by omega)))

#print axioms pullback_rank
#print axioms compatible_exists
#print axioms basis_dimension
end Cyclic.Sharp.Nil
end
