import GowersRankMax
import GowersRankOverlap

/-! The rank-triple lemma. The radial theorem is passed as an explicit
argument. A single exceptional subspace suffices for all three indices. -/
noncomputable section
open Finset Module
open scoped BigOperators RealInnerProductSpace InnerProductSpace
namespace Cyclic.Gowers.Rank
open Counting
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type} [AddCommGroup H] [Fintype H]

open scoped Classical

def lifted (W : Submodule ℝ E) (T : E ≃ₗ[ℝ] E) (A : Submodule ℝ E) :=
  (residue W A).map T.toLinearMap

def project (W : Submodule ℝ E) (T : E ≃ₗ[ℝ] E) (u : E) := T (Wᗮ.starProjection u)

theorem project_mem (W : Submodule ℝ E) (T : E ≃ₗ[ℝ] E)
    {A : Submodule ℝ E} {u : E} (hu : u ∈ A) : project W T u ∈ lifted W T A := by
  refine Submodule.mem_map_of_mem (f := T.toLinearMap)
    (p := residue W A) (r := Wᗮ.starProjection u) ?_
  refine ⟨?_,Wᗮ.starProjection_apply_mem u⟩
  rw [Submodule.starProjection_orthogonal_val]
  exact (W ⊔ A).sub_mem (Submodule.mem_sup_right hu)
    (Submodule.mem_sup_left (W.starProjection_apply_mem u))

theorem project_zero (W : Submodule ℝ E) (T : E ≃ₗ[ℝ] E) (u : E) :
    project W T u = 0 ↔ u ∈ W := by
  rw [project, map_eq_zero_iff _ T.injective, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

theorem direct_of_small (W : Submodule ℝ E) (T : E ≃ₗ[ℝ] E) (A B C : Submodule ℝ E)
    (h : overlap (lifted W T A) (lifted W T B) + overlap (lifted W T A) (lifted W T C)
      + overlap (lifted W T B) (lifted W T C) ≤ 1/16) : Direct A B C W := by
  have ha := overlap_nonneg (lifted W T A) (lifted W T B)
  have hb := overlap_nonneg (lifted W T A) (lifted W T C)
  have hc := overlap_nonneg (lifted W T B) (lifted W T C)
  intro u hu v hv w hw hs
  have he : project W T u + project W T v + project W T w = 0 := by
    have ht := (project_zero W T _).mpr hs
    simpa only [project, map_add] using ht
  obtain ⟨h1,h2,h3⟩ := direct_zero (by linarith only [h,hb,hc])
    (by linarith only [h,ha,hc]) (by linarith only [h,ha,hb])
    (project_mem W T hu) (project_mem W T hv) (project_mem W T hw) he
  exact ⟨(project_zero _ _ _).mp h1,(project_zero _ _ _).mp h2,(project_zero _ _ _).mp h3⟩

def loss (V : H → Submodule ℝ E) (z : H × H) : ℝ :=
  overlap (V z.1) (V z.2) + overlap (V z.1) (V (z.1+z.2)) +
    overlap (V z.2) (V (z.1+z.2))

omit [Fintype H] in
theorem loss_nn (V : H → Submodule ℝ E) (z : H × H) : 0 ≤ loss V z :=
  add_nonneg (add_nonneg (overlap_nonneg _ _) (overlap_nonneg _ _)) (overlap_nonneg _ _)

theorem mean_loss (V : H → Submodule ℝ E) {b : ℝ}
    (hv : ∀ i, (𝔼 j, overlap (V i) (V j)) ≤ b) :
    (𝔼 z, loss V z) ≤ 3*b := by
  have h0 : (𝔼 i, 𝔼 j, overlap (V i) (V j)) ≤ b :=
    expect_le univ_nonempty fun i _ => hv i
  have h1 (i : H) : (𝔼 j, overlap (V i) (V (i+j))) = 𝔼 j, overlap (V i) (V j) :=
    Fintype.expect_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  have h2 (j : H) : (𝔼 i, overlap (V j) (V (i+j))) = 𝔼 i, overlap (V j) (V i) :=
    Fintype.expect_equiv (Equiv.addRight j) _ _ fun _ => rfl
  rw [← univ_product_univ, expect_product]
  simp only [loss, expect_add_distrib, h1]
  rw [expect_comm (f := fun i j => overlap (V j) (V (i+j)))]
  simp only [h2]
  linarith

theorem markov (P : H × H → Prop) (V : H → Submodule ℝ E)
    (hP : ∀ z, loss V z ≤ 1/16 → P z)
    (hl : (𝔼 z, loss V z) ≤ 1/1600) :
    (99:ℝ)/100 * size H^2 ≤ num P := by
  have he : (1:ℝ) ≤ 𝔼 z : H × H, ((if P z then (1:ℝ) else 0) + 16 * loss V z) := by
    apply le_expect univ_nonempty
    intro z _
    split
    · linarith [loss_nn V z]
    · next h => linarith [not_le.mp (mt (hP z) h)]
  rw [expect_add_distrib, ← mul_expect] at he
  have ht : (99:ℝ)/100 ≤ 𝔼 z, if P z then (1:ℝ) else 0 := by linarith
  rw [Fintype.expect_eq_sum_div_card, ← num_sum] at ht
  change (99:ℝ)/100 ≤ num P / size (H × H) at ht
  rw [le_div_iff₀ (size_pos _), size_prod, ← sq] at ht
  exact ht

theorem triple (hrad : Radial) (U : H → Submodule ℝ E) (d : ℕ)
    (hd : ∀ x, finrank ℝ (U x) ≤ d) :
    ∃ W : Submodule ℝ E, finrank ℝ W ≤ 100000*(1+d)^2 ∧
      (99:ℝ)/100 * size H^2 ≤ num (fun z : H × H =>
        ∀ u ∈ U z.1, ∀ v ∈ U z.2, ∀ w ∈ U (z.1+z.2),
          u+v+w ∈ W → u ∈ W ∧ v ∈ W ∧ w ∈ W) := by
  obtain ⟨W,hW⟩ := maximal U (penalty d)
  have hα := penalty_pos d
  obtain ⟨T,hT⟩ := hrad (fun i => residue W (U i)) (β := 2*penalty d) hα.le
    (by linarith) (residue_condition U hα.le hW)
  let V := fun i => lifted W T (U i)
  have he (i : H) : finrank ℝ (V i) ≤ d := by
    unfold V lifted
    rw [LinearEquiv.finrank_map_eq]
    exact (residue_rank _ _).trans (hd i)
  have hm (i : H) : (𝔼 j, overlap (V i) (V j)) ≤ 2*penalty d*d := by
    apply le_trans (overlap_mean V (V i) hT)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (he i)) (by positivity)
  refine ⟨W,rank_bound hd hW,markov _ V (fun z => direct_of_small W T _ _ _) ?_⟩
  apply le_trans (mean_loss V hm)
  unfold penalty
  have hd' : (0:ℝ) ≤ d := Nat.cast_nonneg d
  field_simp
  linarith

#print axioms maximal
#print axioms direct_of_small
#print axioms mean_loss
#print axioms triple
end Cyclic.Gowers.Rank
