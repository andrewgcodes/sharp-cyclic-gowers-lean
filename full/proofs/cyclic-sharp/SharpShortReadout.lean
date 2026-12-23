import SharpShortReadoutVertex
import SharpShortStability
import SharpLinkApprox

/-! Haar four-cube stability and bounded continuous approximation for
functions defined up to almost-everywhere equality. -/
noncomputable section
namespace Cyclic.Sharp.Regular
open Coord MeasureTheory Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} (G : Model d) {f g : G.Space → ℂ}

lemma ae_vertex {P : G.Space → Prop} (h : ∀ᵐ x ∂G.haar, P x) :
    ∀ᵐ q ∂G.haarFour, ∀ w : Vertex 4, P (q w) :=
  ae_all_iff.mpr fun w => (vertex_preserving G w).quasiMeasurePreserving.ae h

theorem integral_vertex (w : Vertex 4) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : G.Space → E} (h : AEStronglyMeasurable F G.haar) :
    (∫ q, F (q w) ∂G.haarFour) = ∫ x, F x ∂G.haar := by
  have hp := vertex_preserving G w
  rw [← hp.map_eq] at h ⊢
  exact (integral_map hp.aemeasurable h).symm

theorem fourth_integrable (hf : AEStronglyMeasurable f G.haar)
    (hfu : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) :
    Integrable (fun q => ∏ w : Vertex 4, Gowers.twist w.card (f (q w))) G.haarFour := by
  have hm (w : Vertex 4) :
      AEStronglyMeasurable (fun q => Gowers.twist w.card (f (q w))) G.haarFour := by
    have hw := hf.comp_quasiMeasurePreserving (vertex_preserving G w).quasiMeasurePreserving
    unfold Gowers.twist
    split
    · exact hw
    · exact Complex.continuous_conj.comp_aestronglyMeasurable hw
  have hh := univ.aestronglyMeasurable_prod (fun w _ => hm w)
  have he : (fun q : Vertex 4 → G.Space => ∏ w : Vertex 4, Gowers.twist w.card (f (q w))) =
      ∏ w : Vertex 4, fun q => Gowers.twist w.card (f (q w)) := by
    funext q
    rw [Finset.prod_apply]
  rw [he]
  apply Integrable.of_bound hh 1
  filter_upwards [ae_vertex G hfu] with q hq
  rw [Finset.prod_apply,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => by
    rw [Gowers.norm_twist]; exact hq w)

theorem measFourth_congr (he : f =ᵐ[G.haar] g) : measFourth G f = measFourth G g := by
  apply integral_congr_ae
  filter_upwards [ae_vertex G he] with q hq
  exact prod_congr rfl fun w _ => congrArg (Gowers.twist w.card) (hq w)

theorem measFourth_dist (hf : AEStronglyMeasurable f G.haar)
    (hg : AEStronglyMeasurable g G.haar) (hfu : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1)
    (hgu : ∀ᵐ x ∂G.haar, ‖g x‖ ≤ 1) :
    ‖measFourth G f - measFourth G g‖ ≤ 16 * ∫ x, ‖f x-g x‖ ∂G.haar := by
  let u := fun (w : Vertex 4) (q : Vertex 4 → G.Space) => ‖f (q w)-g (q w)‖
  have hi := ((Integrable.of_bound hf 1 hfu).sub (Integrable.of_bound hg 1 hgu)).norm
  have hu (w : Vertex 4) : Integrable (u w) G.haarFour :=
    (vertex_preserving G w).integrable_comp_of_integrable hi
  have he (w : Vertex 4) : (∫ q, u w q ∂G.haarFour) = ∫ x, ‖f x-g x‖ ∂G.haar :=
    integral_vertex G w hi.aestronglyMeasurable
  rw [measFourth,measFourth,← integral_sub (fourth_integrable G hf hfu) (fourth_integrable G hg hgu)]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum univ (fun w _ => hu w)) ?_).trans_eq ?_
  · filter_upwards [ae_vertex G hfu,ae_vertex G hgu] with q h₁ h₂
    refine (Sharp.prod_dist _ _ _ (fun w => by rw [Gowers.norm_twist]; exact h₁ w)
      (fun w => by rw [Gowers.norm_twist]; exact h₂ w)).trans ?_
    apply sum_le_sum
    intro w _
    unfold Gowers.twist
    split
    · exact le_rfl
    · rw [← map_sub,Complex.norm_conj]
  · rw [integral_finsetSum _ (fun w _ => hu w)]
    simp only [he,sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul]
    norm_num

theorem approx_fourth (hf : AEStronglyMeasurable f G.haar) (hfu : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ F : Readout G, (∀ x, ‖F x‖ ≤ 1) ∧ (∫ x, ‖f x-F x‖ ∂G.haar) ≤ η ∧
      ‖measFourth G f - fourth G F‖ ≤ 16*η := by
  have hi := Integrable.of_bound hf 1 hfu
  obtain ⟨u,hu,hiu⟩ := hi.exists_boundedContinuous_integral_sub_le hη
  let F : Readout G := ⟨fun x => clip (u x),Assembly.clip_continuous.comp u.continuous⟩
  have hF (x) : ‖F x‖ ≤ 1 := norm_clip _
  have he : (∫ x, ‖f x - F x‖ ∂G.haar) ≤ η := by
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hi.sub hiu).norm ?_) hu
    filter_upwards [hfu] with x hx
    simpa only [clip_eq hx] using! clip_contract (f x) (u x)
  refine ⟨F,hF,he,?_⟩
  exact (measFourth_dist G hf F.continuous.aestronglyMeasurable hfu
    (Filter.Eventually.of_forall hF)).trans (mul_le_mul_of_nonneg_left he (by norm_num))

#print axioms vertex_preserving
#print axioms measFourth_congr
#print axioms measFourth_dist
#print axioms approx_fourth
end Cyclic.Sharp.Regular
end
