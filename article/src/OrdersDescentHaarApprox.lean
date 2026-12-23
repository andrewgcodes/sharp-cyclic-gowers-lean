import OrdersHaarDefs
import SharpShortStability
import SharpLinkApprox

/-! Haar cube stability and bounded continuous approximation for
functions defined up to almost-everywhere equality. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset
open Cyclic.Coord (clip norm_clip clip_eq clip_contract)
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (a : ℕ) {f g : G.Space → ℂ}

lemma ae_vertex {P : G.Space → Prop} (h : ∀ᵐ x ∂G.haar, P x) :
    ∀ᵐ q ∂(G.haarCubes a), ∀ w : Vertex a, P (q w) :=
  ae_all_iff.mpr fun w => (G.marginal a w).quasiMeasurePreserving.ae h

theorem integral_vertex (w : Vertex a) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : G.Space → E} (h : AEStronglyMeasurable F G.haar) :
    (∫ q, F (q w) ∂(G.haarCubes a)) = ∫ x, F x ∂G.haar := by
  have hp := G.marginal a w
  rw [← hp.map_eq] at h ⊢
  exact (integral_map hp.aemeasurable h).symm

theorem mean_integrable (hf : AEStronglyMeasurable f G.haar)
    (hfu : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) :
    Integrable (fun q => ∏ w : Vertex a, Gowers.twist w.card (f (q w))) (G.haarCubes a) := by
  have hm (w : Vertex a) :
      AEStronglyMeasurable (fun q => Gowers.twist w.card (f (q w))) (G.haarCubes a) := by
    have hw := hf.comp_quasiMeasurePreserving (G.marginal a w).quasiMeasurePreserving
    unfold Gowers.twist
    split
    · exact hw
    · exact Complex.continuous_conj.comp_aestronglyMeasurable hw
  have hh := univ.aestronglyMeasurable_prod (fun w _ => hm w)
  have he : (fun q : Vertex a → G.Space => ∏ w : Vertex a, Gowers.twist w.card (f (q w))) =
      ∏ w : Vertex a, fun q => Gowers.twist w.card (f (q w)) := by
    funext q
    rw [Finset.prod_apply]
  rw [he]
  apply Integrable.of_bound hh 1
  filter_upwards [G.ae_vertex a hfu] with q hq
  rw [Finset.prod_apply,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => by
    rw [Gowers.norm_twist]; exact hq w)

theorem meanCube_ae (he : f =ᵐ[G.haar] g) : G.meanCube a f = G.meanCube a g := by
  apply integral_congr_ae
  filter_upwards [G.ae_vertex a he] with q hq
  exact prod_congr rfl fun w _ => congrArg (Gowers.twist w.card) (hq w)

theorem meanCube_dist (hf : AEStronglyMeasurable f G.haar)
    (hg : AEStronglyMeasurable g G.haar) (hfu : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1)
    (hgu : ∀ᵐ x ∂G.haar, ‖g x‖ ≤ 1) :
    ‖G.meanCube a f - G.meanCube a g‖ ≤ (2:ℝ)^a * ∫ x, ‖f x-g x‖ ∂G.haar := by
  let u := fun (w : Vertex a) (q : Vertex a → G.Space) => ‖f (q w)-g (q w)‖
  have hi := ((Integrable.of_bound hf 1 hfu).sub (Integrable.of_bound hg 1 hgu)).norm
  have hu (w : Vertex a) : Integrable (u w) (G.haarCubes a) :=
    (G.marginal a w).integrable_comp_of_integrable hi
  have he (w : Vertex a) : (∫ q, u w q ∂(G.haarCubes a)) = ∫ x, ‖f x-g x‖ ∂G.haar :=
    G.integral_vertex a w hi.aestronglyMeasurable
  unfold meanCube mixed productAt
  rw [← integral_sub (G.mean_integrable a hf hfu) (G.mean_integrable a hg hgu)]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum univ (fun w _ => hu w)) ?_).trans_eq ?_
  · filter_upwards [G.ae_vertex a hfu,G.ae_vertex a hgu] with q h₁ h₂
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

theorem approx_meanCube (hf : AEStronglyMeasurable f G.haar) (hfu : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ F : Readout G, (∀ x, ‖F x‖ ≤ 1) ∧ (∫ x, ‖f x-F x‖ ∂G.haar) ≤ η ∧
      ‖G.meanCube a f - G.meanCube a F‖ ≤ (2:ℝ)^a * η := by
  have hi := Integrable.of_bound hf 1 hfu
  obtain ⟨u,hu,hiu⟩ := hi.exists_boundedContinuous_integral_sub_le hη
  let F : Readout G := ⟨fun x => clip (u x),Sharp.Assembly.clip_continuous.comp u.continuous⟩
  have hF (x) : ‖F x‖ ≤ 1 := norm_clip _
  have he : (∫ x, ‖f x - F x‖ ∂G.haar) ≤ η := by
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hi.sub hiu).norm ?_) hu
    filter_upwards [hfu] with x hx
    simpa only [clip_eq hx] using! clip_contract (f x) (u x)
  refine ⟨F,hF,he,?_⟩
  exact (G.meanCube_dist a hf F.continuous.aestronglyMeasurable hfu
    (Filter.Eventually.of_forall hF)).trans (mul_le_mul_of_nonneg_left he (by positivity))

#print axioms mean_integrable
#print axioms meanCube_ae
#print axioms meanCube_dist
#print axioms approx_meanCube
end Cyclic.Orders.Nil.Model
end
