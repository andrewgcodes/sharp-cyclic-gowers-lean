import SharpBalanceDefs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A uniform sup-norm net for the bounded, nonexpanding functions.
Only compactness of the domain and properness of a finite product of
closed disks are needed. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Metric
open scoped Classical
set_option autoImplicit false

theorem finite_cover {X : Type} [MetricSpace X] [CompactSpace X] {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset C(X,ℂ), (∀ g ∈ S, ∀ x, ‖g x‖ ≤ 1) ∧
      ∀ f : C(X,ℂ), (∀ x, ‖f x‖ ≤ 1) → LipschitzWith 1 f →
        ∃ g ∈ S, ∀ x, ‖f x - g x‖ ≤ ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨T,_,hT,ht⟩ := (isCompact_univ (X := X)).finite_cover_balls hp
  let _ := hT.fintype
  let F := {f : C(X,ℂ) // (∀ x, ‖f x‖ ≤ 1) ∧ LipschitzWith 1 f}
  let eval : F → (T → ℂ) := fun f x => f.val x.val
  have hsub : Set.range eval ⊆ closedBall 0 1 := by
    rintro _ ⟨f,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => f.property.1 _)
  have hb := (isCompact_closedBall (0 : T → ℂ) 1).totallyBounded.subset hsub
  obtain ⟨A,hA,ha,hcover⟩ := Metric.finite_approx_of_totallyBounded hb _ hp
  let _ := ha.fintype
  choose g hg using fun x : A => hA x.property
  refine ⟨Finset.univ.image (fun x => (g x).val),?_,?_⟩
  · intro f hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
    exact (g x).property.1
  intro f hu hl
  let f' : F := ⟨f,hu,hl⟩
  obtain ⟨a,ha',h⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self (f := eval) f'))
  let x : A := ⟨a,ha'⟩
  refine ⟨(g x).val,Finset.mem_image_of_mem _ (Finset.mem_univ x),fun y => ?_⟩
  obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  have hdist : dist (eval f') (eval (g x)) < ε/3 := by rw [hg];exact h
  have hmid : dist (f z) ((g x).val z) ≤ ε/3 :=
    (dist_le_pi_dist (eval f') (eval (g x)) (⟨z,hz⟩ : T)).trans hdist.le
  have h₁ := hl.dist_le_mul y z
  have h₂ := (g x).property.2.dist_le_mul z y
  simp only [NNReal.coe_one,one_mul,dist_comm z y] at h₁ h₂
  rw [← dist_eq_norm_sub]
  exact (dist_triangle4 _ (f z) ((g x).val z) _).trans (by
    have h₃ : dist y z < ε/3 := hy
    linarith)

#print axioms finite_cover
end Cyclic.Sharp.Balance
end
