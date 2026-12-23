import GowersRankDefs

/-!
Maximizing the intersection dimension with a dimension penalty.
We represent the images in the quotient by subspaces of the orthogonal
complement, keeping the same ambient space throughout.
-/
noncomputable section
open Finset Module
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace Cyclic.Gowers.Rank
open Counting
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type} [AddCommGroup H] [Fintype H]

def residue (W A : Submodule ℝ E) := (W ⊔ A) ⊓ Wᗮ

def score (U : H → Submodule ℝ E) (α : ℝ) (W : Submodule ℝ E) :=
  (𝔼 i, (finrank ℝ ↥(U i ⊓ W) : ℝ)) - α * finrank ℝ W

def penalty (d : ℕ) : ℝ := 1 / (100000 * (1 + (d:ℝ)))

theorem penalty_pos (d : ℕ) : 0 < penalty d := by unfold penalty; positivity

theorem finite_maximum {X I : Type} [Finite I] (x : X) (code : X → I) (value : I → ℝ) :
    ∃ w : X, ∀ v : X, value (code v) ≤ value (code w) := by
  classical
  have hs := (Set.range code).toFinite
  have h (v : X) : code v ∈ hs.toFinset := hs.mem_toFinset.mpr ⟨v,rfl⟩
  obtain ⟨p,hp,he⟩ := exists_max_image hs.toFinset value ⟨_,h x⟩
  obtain ⟨w,rfl⟩ := hs.mem_toFinset.mp hp
  exact ⟨w,fun v => he _ (h v)⟩

omit [AddCommGroup H] in
theorem maximal (U : H → Submodule ℝ E) (α : ℝ) :
    ∃ W, ∀ V, score U α V ≤ score U α W := by
  classical
  let I := Fin (finrank ℝ E + 1)
  let code : Submodule ℝ E → I × (H → I) := fun V =>
    (⟨finrank ℝ V,Nat.lt_succ_of_le (Submodule.finrank_le _)⟩,
     fun i => ⟨finrank ℝ ↥(U i ⊓ V), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩)
  let value := fun p : I × (H → I) =>
    (𝔼 i, ((p.2 i).val:ℝ)) - α * (p.1.val:ℝ)
  obtain ⟨W,h⟩ := finite_maximum ⊥ code value
  have he (V : Submodule ℝ E) : score U α V = value (code V) := rfl
  refine ⟨W,fun V => ?_⟩
  rw [he, he]
  exact h V

theorem rank_bound {U : H → Submodule ℝ E} {d : ℕ} (hd : ∀ i, finrank ℝ (U i) ≤ d)
    {W : Submodule ℝ E} (hW : ∀ V, score U (penalty d) V ≤ score U (penalty d) W) :
    finrank ℝ W ≤ 100000*(1+d)^2 := by
  have h0 := hW ⊥
  have hb : (𝔼 i, (finrank ℝ ↥(U i ⊓ W) : ℝ)) ≤ d :=
    expect_le univ_nonempty fun i _ =>
      Nat.cast_le.mpr ((Submodule.finrank_mono inf_le_left).trans (hd i))
  have h1 : 0 ≤ score U (penalty d) ⊥ := by
    rw [score, finrank_bot,Nat.cast_zero,mul_zero,sub_zero]
    exact expect_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 := h1.trans h0
  rw [score,sub_nonneg] at h2
  have he := h2.trans hb
  rw [penalty, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at he
  have hn : (0:ℝ) ≤ d := Nat.cast_nonneg _
  exact_mod_cast (show (finrank ℝ W : ℝ) ≤ 100000*(1+(d:ℝ))^2 by nlinarith)

theorem add_rank (W A : Submodule ℝ E) (ha : A ≤ Wᗮ) :
    finrank ℝ ↥(W ⊔ A) = finrank ℝ W + finrank ℝ A := by
  have hi := W.orthogonal_disjoint.mono_right ha
  have he := W.finrank_sup_add_finrank_inf_eq A
  rwa [hi.eq_bot, finrank_bot, add_zero] at he

theorem residue_rank (W A : Submodule ℝ E) : finrank ℝ (residue W A) ≤ finrank ℝ A := by
  have hm : W ⊔ residue W A ≤ W ⊔ A := sup_le le_sup_left inf_le_left
  have ht := Submodule.finrank_mono hm
  rw [add_rank W (residue W A) inf_le_right] at ht
  exact Nat.le_of_add_le_add_left (ht.trans (W.finrank_add_le_finrank_add_finrank A))

theorem residue_intersection (W A Q : Submodule ℝ E) :
    finrank ℝ ↥(A ⊓ W) + finrank ℝ ↥(residue W A ⊓ Q) ≤ finrank ℝ ↥(A ⊓ (W ⊔ Q)) := by
  have hm : W ⊔ (residue W A ⊓ Q) ≤ (W ⊔ A) ⊓ (W ⊔ Q) := by
    apply le_inf
    · exact sup_le le_sup_left (le_trans inf_le_left inf_le_left)
    · exact sup_le_sup_left inf_le_right _
  rw [sup_inf_assoc_of_le A (show W ≤ W ⊔ Q from le_sup_left)] at hm
  have ht := Submodule.finrank_mono hm
  rw [add_rank W (residue W A ⊓ Q) (le_trans inf_le_left (show residue W A ≤ Wᗮ from inf_le_right))] at ht
  have he := W.finrank_sup_add_finrank_inf_eq (A ⊓ (W ⊔ Q))
  have hmeet : W ⊓ (A ⊓ (W ⊔ Q)) = A ⊓ W := by
    rw [← inf_assoc, inf_eq_left.mpr (show W ⊓ A ≤ W ⊔ Q from
      le_trans inf_le_left le_sup_left),inf_comm]
  rw [hmeet] at he
  omega

omit [AddCommGroup H] in
theorem residue_condition (U : H → Submodule ℝ E) {W : Submodule ℝ E} {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ V, score U α V ≤ score U α W) (Q : Submodule ℝ E) :
    (𝔼 i, (finrank ℝ ↥(residue W (U i) ⊓ Q) : ℝ)) ≤ α * finrank ℝ Q := by
  have hm : (𝔼 i, (finrank ℝ ↥(U i ⊓ W) : ℝ)) +
        (𝔼 i, (finrank ℝ ↥(residue W (U i) ⊓ Q) : ℝ)) ≤
        𝔼 i, (finrank ℝ ↥(U i ⊓ (W ⊔ Q)) : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun i _ => by exact_mod_cast residue_intersection W (U i) Q
  have he := hW (W ⊔ Q)
  unfold score at he
  have hr : (finrank ℝ ↥(W ⊔ Q) : ℝ) ≤ (finrank ℝ W : ℝ) + finrank ℝ Q := by
    exact_mod_cast W.finrank_add_le_finrank_add_finrank Q
  linarith only [he,hm,mul_le_mul_of_nonneg_left hr hα]

#print axioms rank_bound
#print axioms residue_condition
end Cyclic.Gowers.Rank
