import GowersRankMax

/-! Choose the exceptional space over the original field. The image in
the quotient satisfies the dimension-density inequality on every subspace. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι] {α : ℝ}
section Linear
variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

def Slope (V : ι → Submodule K E) (α : ℝ) : Prop :=
  ∀ L : Submodule K E, (𝔼 i, (finrank K ↥(L ⊓ V i) : ℝ)) ≤ α * finrank K L

lemma split_rank (T : E →ₗ[K] F) (L : Submodule K E) [FiniteDimensional K L] :
    finrank K (L.map T) + finrank K ↥(L ⊓ T.ker) = finrank K L := by
  have h := (T.comp L.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

omit [Nonempty ι] in
lemma Slope.transport {V : ι → Submodule K E} (h : Slope V α) (e : E ≃ₗ[K] F) :
    Slope (fun i => (V i).map e.toLinearMap) α := by
  intro W
  let L := W.comap e.toLinearMap
  have he : L.map e.toLinearMap = W :=
    Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective W
  rw [← he,e.finrank_map_eq]
  refine le_trans (expect_le_expect (fun i _ => ?_)) (h L)
  dsimp only
  rw [← Submodule.map_inf _ (show Function.Injective e.toLinearMap from e.injective),e.finrank_map_eq]

def defect (A B C : Submodule K E) := finrank K ↥(A ⊓ (B ⊔ C))

lemma defect_map (e : E ≃ₗ[K] F) (A B C : Submodule K E) :
    defect (A.map e.toLinearMap) (B.map e.toLinearMap) (C.map e.toLinearMap) =
      defect A B C := by
  unfold defect
  rw [← Submodule.map_sup,← Submodule.map_inf _ (show Function.Injective e.toLinearMap from
    e.injective),e.finrank_map_eq]

variable [FiniteDimensional K E]

lemma quotient_step (W A : Submodule K E) (L : Submodule K (E ⧸ W)) :
    finrank K ↥(W ⊓ A) + finrank K ↥(L ⊓ A.map W.mkQ) =
      finrank K ↥(L.comap W.mkQ ⊓ A) := by
  have he : (L.comap W.mkQ ⊓ A).map W.mkQ = L ⊓ A.map W.mkQ := by
    ext z
    constructor
    · rintro ⟨y,⟨hy,ha⟩,rfl⟩
      exact ⟨hy,y,ha,rfl⟩
    rintro ⟨hz,y,ha,rfl⟩
    exact ⟨y,⟨hz,ha⟩,rfl⟩
  have hk : L.comap W.mkQ ⊓ A ⊓ W = W ⊓ A := by
    have hw : W ≤ L.comap W.mkQ := by
      intro z hz
      rw [Submodule.mem_comap,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hz]
      exact L.zero_mem
    rw [inf_comm _ W,← inf_assoc,inf_eq_left.mpr hw]
  have hh := split_rank W.mkQ (L.comap W.mkQ ⊓ A)
  rw [he,W.ker_mkQ,hk,add_comm] at hh
  exact hh

lemma quotient_dim (W : Submodule K E) (L : Submodule K (E ⧸ W)) :
    finrank K (L.comap W.mkQ) = finrank K W + finrank K L := by
  have h := quotient_step W ⊤ L
  rw [inf_top_eq,Submodule.map_top,LinearMap.range_eq_top.mpr W.mkQ_surjective,
    inf_top_eq,inf_top_eq] at h
  exact h.symm

def score (V : ι → Submodule K E) (α : ℝ) (W : Submodule K E) :=
  (𝔼 i, (finrank K ↥(W ⊓ V i) : ℝ)) - α * finrank K W

omit [Nonempty ι] in
lemma maximal (V : ι → Submodule K E) (α : ℝ) :
    ∃ W, ∀ T, score V α T ≤ score V α W := by
  let I := Fin (finrank K E + 1)
  let code : Submodule K E → I × (ι → I) := fun T =>
    (⟨finrank K T,Nat.lt_succ_of_le (Submodule.finrank_le _)⟩,
     fun i => ⟨finrank K ↥(T ⊓ V i), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩)
  let val := fun t : I × (ι → I) => (𝔼 i, ((t.2 i).val:ℝ)) - α * (t.1.val:ℝ)
  exact Gowers.Rank.finite_maximum ⊥ code val

theorem choose (V : ι → Submodule K E) (d : ℕ) (hd : ∀ i, finrank K (V i) ≤ d)
    (hα : 0 < α) :
    ∃ W : Submodule K E, (finrank K W:ℝ) ≤ d / α ∧
      Slope (fun i => (V i).map W.mkQ) α := by
  obtain ⟨W,hW⟩ := maximal V α
  refine ⟨W,?_,?_⟩
  · have ht := hW ⊥
    have hp : 0 ≤ score V α ⊥ := by
      rw [score,finrank_bot,Nat.cast_zero,mul_zero,sub_zero]
      exact expect_nonneg fun _ _ => Nat.cast_nonneg _
    have hh := hp.trans ht
    rw [score,sub_nonneg] at hh
    rw [le_div_iff₀ hα,mul_comm]
    exact hh.trans (expect_le univ_nonempty fun i _ =>
      Nat.cast_le.mpr ((Submodule.finrank_mono inf_le_right).trans (hd i)))
  intro L
  have h := hW (L.comap W.mkQ)
  simp only [score,quotient_dim,← quotient_step W,Nat.cast_add,expect_add_distrib] at h
  linarith only [h]

#print axioms split_rank
#print axioms choose
end Linear
end Cyclic.Orders.Drop
end
