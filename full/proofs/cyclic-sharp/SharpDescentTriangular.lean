import SharpDescentFrame

/-! Integer elimination giving a basis with a dual right inverse all
of whose entries have absolute value at most one. -/
noncomputable section
namespace Cyclic.Sharp.Readout
open Module Finset
set_option autoImplicit false

variable {d e : ℕ} {S : Finset (Fin d)} {M : Submodule ℤ (Z d)} {j : Fin d}

lemma unitDual_bound {w : Z d} (hw : w j ≠ 0) (k : Fin d) : |unitDual j w k| ≤ 1 := by
  by_cases h : k = j
  · subst k
    rw [unitDual,Pi.single_eq_same,abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs hw
  · simp [unitDual,h]

def Frame.extend (B : Frame (vanish M j) S e) (hj : j ∉ S)
    (w : Z d) (hw : w ∈ M) (hn : w j ≠ 0) (hp : ∀ x ∈ M, ∃ a : ℤ, x j = a * w j)
    (hs : ∀ i, |pair (B.col i) (rat w)| ≤ 1) : Frame M (insert j S) (e+1) where
  row := Fin.cons w B.row
  col := Fin.cons (unitDual j w)
    (fun i => B.col i - pair (B.col i) (rat w) • unitDual j w)
  mem := by
    intro i
    induction i using Fin.cases with
    | zero => exact hw
    | succ i => exact ((mem_vanish _).mp (B.mem i)).1
  generates := by
    intro x hx
    obtain ⟨a,ha⟩ := hp x hx
    have h : x-a • w ∈ vanish M j := (mem_vanish _).mpr
      ⟨M.sub_mem hx (M.smul_mem a hw),by rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ha,sub_self]⟩
    obtain ⟨b,hb⟩ := B.generates _ h
    refine ⟨Fin.cons a b,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hb,add_sub_cancel]
  dual := by
    have h₀ : pair (unitDual j w) (rat w) = 1 := by
      rw [pair_unit,mul_inv_cancel₀ (by exact_mod_cast hn)]
    have h₁ (i : Fin e) : pair (unitDual j w) (rat (B.row i)) = 0 := by
      rw [pair_unit,((mem_vanish _).mp (B.mem i)).2,Int.cast_zero,zero_mul]
    intro i k
    induction i using Fin.cases <;> induction k using Fin.cases <;>
      simp [h₀,h₁,pair_adjust,B.dual]
    exact (Fin.succ_ne_zero _).symm
  bound := by
    intro i k
    induction i using Fin.cases with
    | zero => exact unitDual_bound hn k
    | succ i =>
      simp only [Fin.cons_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : k = j
      · subst k
        rw [B.support i j hj,zero_sub,abs_neg,abs_mul]
        exact mul_le_one₀ (hs i) (abs_nonneg _) (unitDual_bound hn _)
      · simpa [unitDual,h] using B.bound i k
  support := by
    intro i k hk
    have h : k ≠ j := fun e => hk (by rw [e]; exact mem_insert_self _ _)
    have hs' : k ∉ S := fun e => hk (mem_insert_of_mem e)
    induction i using Fin.cases <;> simp [unitDual,h,B.support _ _ hs']

theorem frame_exists (M : Submodule ℤ (Z d)) (S : Finset (Fin d))
    (hM : ∀ x ∈ M, ∀ i ∉ S, x i = 0) : ∃ e, Nonempty (Frame M S e) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨0,⟨⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_,
      (fun i => Fin.elim0 i),(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩⟩⟩
    intro x hx
    exact ⟨0,by rw [Fintype.sum_empty]; exact funext fun i => (hM x hx i (by simp)).symm⟩
  | @insert j S hj ih =>
    by_cases h : ∃ x ∈ M, x j ≠ 0
    · have hv : ∀ x ∈ vanish M j, ∀ k ∉ S, x k = 0 := by
        intro x hx k hk
        obtain ⟨h₁,h₂⟩ := (mem_vanish _).mp hx
        by_cases he : k = j
        · exact he.symm ▸ h₂
        · exact hM x h₁ k (by simp [he,hk])
      obtain ⟨e,⟨B⟩⟩ := ih _ hv
      obtain ⟨u,hu,hn,hp⟩ := pivot h
      obtain ⟨w,hw,he,hs⟩ := B.round u hu
      exact ⟨e+1,⟨B.extend hj w hw (he.symm ▸ hn) (by rw [he]; exact hp) hs⟩⟩
    · push Not at h
      have hv : ∀ x ∈ M, ∀ k ∉ S, x k = 0 := by
        intro x hx k hk
        by_cases he : k = j
        · rw [he]; exact h x hx
        · exact hM x hx k (by simp [he,hk])
      obtain ⟨e,⟨B⟩⟩ := ih _ hv
      exact ⟨e,⟨{ B with support := fun i k hk => B.support i k (fun h' => hk (mem_insert_of_mem h')) }⟩⟩

theorem bounded_frame (W : Finset (Z d)) :
    ∃ e ≤ rank W, Nonempty (Frame (Submodule.span ℤ (W : Set (Z d))) univ e) := by
  let M := Submodule.span ℤ (W : Set (Z d))
  obtain ⟨e,⟨B⟩⟩ := frame_exists M univ (by simp)
  have hc : Submodule.span ℚ (Set.range (fun i => rat (B.row i))) ≤
      Submodule.span ℚ (rat '' (W : Set (Z d))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : cast d (B.row i) ∈ M.map (cast d) := Submodule.mem_map.mpr ⟨_,B.mem i,rfl⟩
    unfold M at he
    rw [Submodule.map_span] at he
    exact Submodule.span_le_restrictScalars ℤ ℚ _ he
  have hl := Submodule.finrank_mono hc
  rw [finrank_span_eq_card B.independent,Fintype.card_fin] at hl
  exact ⟨e,hl,⟨B⟩⟩

#print axioms Frame.extend
#print axioms frame_exists
#print axioms bounded_frame

end Cyclic.Sharp.Readout
