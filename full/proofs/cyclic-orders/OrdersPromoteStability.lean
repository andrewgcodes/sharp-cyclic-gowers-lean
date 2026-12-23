import OrdersPromoteAverage
import OrdersDescentHaarApprox

/-! Mixed cube stability under bounded measurable approximation at
each vertex. The only input about the joining is its Haar marginals. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open MeasureTheory Finset
open scoped Classical
set_option autoImplicit false
variable {a d e : ℕ} {G : Model d} {H : Model e} {F A : Vertex a → G.Space → ℂ}

theorem mixed_integrable (hF : ∀ w, AEStronglyMeasurable (F w) G.haar)
    (hf : ∀ w, ∀ᵐ x ∂G.haar, ‖F w x‖ ≤ 1) :
    Integrable (G.productAt F) (G.haarCubes a) := by
  have hm (w : Vertex a) :
      AEStronglyMeasurable (fun q => Gowers.twist w.card (F w (q w))) (G.haarCubes a) := by
    have hw := (hF w).comp_quasiMeasurePreserving (G.marginal a w).quasiMeasurePreserving
    unfold Gowers.twist
    split
    · exact hw
    exact Complex.continuous_conj.comp_aestronglyMeasurable hw
  have ht : ∀ᵐ q ∂G.haarCubes a, ∀ w, ‖F w (q w)‖ ≤ 1 :=
    ae_all_iff.mpr fun w => (G.marginal a w).quasiMeasurePreserving.ae (hf w)
  have he : G.productAt F =
      ∏ w : Vertex a, fun q => Gowers.twist w.card (F w (q w)) := by
    funext q; rw [prod_apply]; rfl
  rw [he]
  refine Integrable.of_bound (univ.aestronglyMeasurable_prod (fun w _ => hm w)) 1 ?_
  filter_upwards [ht] with q hq
  rw [prod_apply,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun w _ => by
    rw [Gowers.norm_twist]; exact hq w

theorem mixed_approx {η : ℝ} (hF : ∀ w, AEStronglyMeasurable (F w) G.haar)
    (hf : ∀ w, ∀ᵐ x ∂G.haar, ‖F w x‖ ≤ 1)
    (hA : ∀ w, AEStronglyMeasurable (A w) G.haar)
    (ha : ∀ w x, ‖A w x‖ ≤ 1)
    (hη : ∀ w, (∫ x, ‖F w x - A w x‖ ∂G.haar) ≤ η) :
    ‖G.mixed a F - G.mixed a A‖ ≤ (2:ℝ)^a * η := by
  let u := fun (w : Vertex a) (q : Vertex a → G.Space) => ‖F w (q w) - A w (q w)‖
  have hau (w) : ∀ᵐ x ∂G.haar, ‖A w x‖ ≤ 1 := Filter.Eventually.of_forall (ha w)
  have hi (w) := ((Integrable.of_bound (hF w) 1 (hf w)).sub
    (Integrable.of_bound (hA w) 1 (hau w))).norm
  have hu (w : Vertex a) : Integrable (u w) (G.haarCubes a) :=
    (G.marginal a w).integrable_comp_of_integrable (hi w)
  have ht : ∀ᵐ q ∂G.haarCubes a, ∀ w, ‖F w (q w)‖ ≤ 1 :=
    ae_all_iff.mpr fun w => (G.marginal a w).quasiMeasurePreserving.ae (hf w)
  rw [Model.mixed,Model.mixed,← integral_sub (mixed_integrable hF hf) (mixed_integrable hA hau)]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum univ (fun w _ => hu w)) ?_).trans ?_
  · filter_upwards [ht] with q hq
    unfold Model.productAt
    refine (Sharp.prod_dist _ _ _ (fun w => by rw [Gowers.norm_twist]; exact hq w)
      (fun w => by rw [Gowers.norm_twist]; exact ha w _)).trans ?_
    refine sum_le_sum fun w _ => ?_
    unfold Gowers.twist
    split
    · exact le_rfl
    rw [← map_sub,Complex.norm_conj]
  rw [integral_finsetSum _ (fun w _ => hu w)]
  refine (sum_le_sum (fun w _ => (G.integral_vertex a w (hi w).aestronglyMeasurable).le.trans
    (hη w))).trans_eq ?_
  simp [Coord.Vertex]

theorem mixed_approx_pull {η : ℝ} (p : Vertex a → H.Space → G.Space)
    (hp : ∀ w, MeasurePreserving (p w) H.haar G.haar)
    (hF : ∀ w, AEStronglyMeasurable (F w) G.haar)
    (hf : ∀ w, ∀ᵐ x ∂G.haar, ‖F w x‖ ≤ 1)
    (hA : ∀ w, AEStronglyMeasurable (A w) G.haar)
    (ha : ∀ w x, ‖A w x‖ ≤ 1)
    (hη : ∀ w, (∫ x, ‖F w x - A w x‖ ∂G.haar) ≤ η) :
    ‖H.mixed a (fun w => F w ∘ p w) - H.mixed a (fun w => A w ∘ p w)‖ ≤ (2:ℝ)^a * η := by
  apply mixed_approx (fun w => (hF w).comp_quasiMeasurePreserving (hp w).quasiMeasurePreserving)
    (fun w => (hp w).quasiMeasurePreserving.ae (hf w))
    (fun w => (hA w).comp_quasiMeasurePreserving (hp w).quasiMeasurePreserving)
    (fun w _ => ha w _)
  intro w
  have hi : AEStronglyMeasurable (fun x => ‖F w x - A w x‖) G.haar := ((hF w).sub (hA w)).norm
  have he := hη w
  rw [← (hp w).map_eq] at hi he
  rw [integral_map (hp w).aemeasurable hi] at he
  exact he

#print axioms mixed_approx_pull
end Cyclic.Orders.Nil.Promote
end
