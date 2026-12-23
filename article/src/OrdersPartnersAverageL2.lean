import OrdersPartnersAverageOrbit

noncomputable section
namespace Cyclic.Orders.Nil
open Finset MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option autoImplicit false

variable {Y L : Type} [TopologicalSpace Y] [MeasurableSpace Y] [Group L] [TopologicalSpace L]
variable {μ : Measure Y} {ρ : Measure (Y × Y)} {R : L → Y → Y}

namespace FaceLaw
open Averaging
variable [BorelSpace Y] (h : FaceLaw μ ρ R)

def joint (h : FaceLaw μ ρ R) (u v : Space μ) := ⟪pull h.snd v,pull h.fst u⟫_ℂ

omit [TopologicalSpace Y] [BorelSpace Y] in
lemma pull_smul {f : Y × Y → Y} (hf : MeasurePreserving f ρ μ) (a : ℝ) (x : Space μ) :
    pull hf (a • x) = a • pull hf x :=
  (Lp.compMeasurePreservingₗᵢ ℝ f hf).map_smul a x

include h

lemma joint_left (u v : Space μ) (l : L) : h.joint (h.translate l u) v = h.joint u v := by
  have h₁ : pull (h.left l) (pull h.snd v) = pull h.snd v := by
    rw [pull_comp]
  have h₂ : pull (h.left l) (pull h.fst u) = pull h.fst (h.translate l u) := by
    change _ = pull h.fst (pull (h.preserving l) u)
    rw [pull_comp,pull_comp]
  rw [joint,joint,← pull_inner (h.left l) (pull h.snd v) (pull h.fst u),h₁,h₂]

lemma joint_right (u v : Space μ) (l : L) : h.joint u (h.translate l v) = h.joint u v := by
  have h₁ : pull (h.right l) (pull h.snd v) = pull h.snd (h.translate l v) := by
    change _ = pull h.snd (pull (h.preserving l) v)
    rw [pull_comp,pull_comp]
  have h₂ : pull (h.right l) (pull h.fst u) = pull h.fst u := by
    rw [pull_comp]
  rw [joint,joint,← pull_inner (h.right l) (pull h.snd v) (pull h.fst u),h₁,h₂]

lemma joint_left_hull {u u' : Space μ} (hu : u' ∈ hull h.translate u) (v : Space μ) :
    h.joint u' v = h.joint u v := by
  refine hull_eq _ _ hu (T := fun w => h.joint w v) ?_ ?_ (h.joint_left u v)
  · exact continuous_const.inner (pull h.fst).continuous
  · intro a b x y
    simp only [joint,map_add,pull_smul,inner_add_right,inner_smul_right_eq_smul]

lemma joint_right_hull (u : Space μ) {v v' : Space μ} (hv : v' ∈ hull h.translate v) :
    h.joint u v' = h.joint u v := by
  refine hull_eq _ _ hv (T := h.joint u) ?_ ?_ (h.joint_right u v)
  · exact (pull h.snd).continuous.inner continuous_const
  · intro a b x y
    simp only [joint,map_add,pull_smul,inner_add_left,inner_smul_left_eq_smul]

variable [SecondCountableTopology Y] [SFinite μ] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L]

lemma projected (u : Space μ) :
    ∃ u' ∈ hull h.translate u, pull h.fst u' = pull h.snd u' := by
  obtain ⟨v,hv,he⟩ := fixed_vector h.translate u h.translate_comp
  exact ⟨v,hv,h.pull_fixed he⟩

omit [SecondCountableTopology Y] [SFinite μ] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L] in
lemma joint_eq {u u' v v' : Space μ}
    (hu : u' ∈ hull h.translate u) (hv : v' ∈ hull h.translate v)
    (he : pull h.fst v' = pull h.snd v') :
    h.joint u v = ⟪v',u'⟫_ℂ := by
  rw [← h.joint_left_hull hu,← h.joint_right_hull _ hv,joint,← he,pull_inner]

theorem cs_L2 (u v : Space μ) :
    ‖h.joint u v‖^2 ≤ ‖h.joint u u‖ * ‖h.joint v v‖ := by
  obtain ⟨u',hu,hu'⟩ := h.projected u
  obtain ⟨v',hv,hv'⟩ := h.projected v
  rw [h.joint_eq hu hv hv',h.joint_eq hu hu hu',h.joint_eq hv hv hv',
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,norm_pow,norm_pow,
    RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg u'),
    abs_of_nonneg (norm_nonneg v'),← mul_pow,mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v' u') 2

theorem diag_L2 (u : Space μ) : h.joint u u = ↑‖h.joint u u‖ := by
  obtain ⟨u',hu,he⟩ := h.projected u
  rw [h.joint_eq hu hu he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg u'),Complex.ofReal_pow]
  rfl

theorem fixed_L2 (u v : Space μ) {δ : ℝ}
    (hb : ∀ l, ‖⟪h.translate l v,u⟫_ℂ‖ ≤ δ) : ‖h.joint u v‖ ≤ δ := by
  obtain ⟨w,hw,he⟩ := h.projected v
  rw [← h.joint_right_hull u hw,joint,← he,pull_inner]
  refine hull_bound _ _ hw (T := fun z => ⟪z,u⟫_ℂ) (continuous_id.inner continuous_const) ?_ hb
  intro a b x y
  rw [inner_add_left,inner_smul_left_eq_smul,inner_smul_left_eq_smul]

#print axioms fixed_L2
#print axioms cs_L2
#print axioms diag_L2
end FaceLaw

end Cyclic.Orders.Nil
end
