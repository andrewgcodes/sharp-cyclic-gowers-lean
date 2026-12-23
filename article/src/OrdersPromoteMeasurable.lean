import OrdersPromoteStability

/-! The same uniform estimate for arbitrary essentially bounded
measurable inputs, both on faces and under the enlarged law. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {a d e j n B : ℕ} {G : Model d} {H : Model e} {δ : ℝ}

theorem Promote.measurable_comparison (p : Vertex a → H.Space → G.Space)
    (hp : ∀ w, MeasurePreserving (p w) H.haar G.haar)
    (h : ∀ A : Vertex a → G.Space → ℂ, (∀ w, Continuous (A w)) → (∀ w x, ‖A w x‖ ≤ 1) →
      ‖H.mixed a (fun w => A w ∘ p w) - G.mixed a A‖ ≤ δ)
    {F : Vertex a → G.Space → ℂ} (hF : ∀ w, AEStronglyMeasurable (F w) G.haar)
    (hf : ∀ w, ∀ᵐ x ∂G.haar, ‖F w x‖ ≤ 1) :
    ‖H.mixed a (fun w => F w ∘ p w) - G.mixed a F‖ ≤ δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (2 * (2:ℝ)^a)
  have hη : 0 < η := by unfold η; positivity
  choose A hA hclose _ using fun w => G.approx_meanCube a (hF w) (hf w) hη
  have hc (w) := (A w).continuous
  have hm (w) := (hc w).aestronglyMeasurable (μ := G.haar)
  have h₁ := mixed_approx_pull p hp hF hf (A := fun w => A w) hm hA hclose
  have h₂ := mixed_approx hF hf (A := fun w => A w) hm hA hclose
  rw [norm_sub_rev] at h₂
  have h₃ := h (fun w => A w) hc hA
  have he : (2:ℝ)^a * η = ε/2 := by unfold η; field_simp
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₃ h₂))).trans_eq
      (by rw [he];ring))

theorem Model.Changes.measurable {c : Vertex a → Vec d} (h : G.Changes c δ)
    {F : Vertex a → G.Space → ℂ} (hF : ∀ w, AEStronglyMeasurable (F w) G.haar)
    (hf : ∀ w, ∀ᵐ x ∂G.haar, ‖F w x‖ ≤ 1) :
    ‖G.mixed a (fun w x => F w (G.leftAction (c w) x)) - G.mixed a F‖ ≤ δ :=
  Promote.measurable_comparison (fun w => G.leftAction (c w))
    (fun _ => G.haar_invariant _) h hF hf

theorem Model.uniform_face_measurable (G : Model d) (hj : 3 ≤ j) (hk : j-1 ≤ G.step)
    (ih : FaceLower j (n*2^j) B)
    {e : Vec d} (he : G.log e ∈ realSpace (G.faceSpace j B))
    (s t : Vertex a) (hst : Disjoint s t) (hcard : s.card+t.card = j)
    {F : Vertex a → G.Space → ℂ} (hF : ∀ w, AEStronglyMeasurable (F w) G.haar)
    (hf : ∀ w, ∀ᵐ x ∂G.haar, ‖F w x‖ ≤ 1) :
    ‖G.mixed a (fun w x => F w (G.leftAction (face s t e w) x)) - G.mixed a F‖ ≤ 2*eps n :=
  (G.uniform_face hj hk ih he s t hst hcard).measurable hF hf

namespace Promote

theorem Upgrade.compare_measurable {J : Model d} {π : G.Hom J}
    (h : Upgrade G J j B π) (hj : 3 ≤ j) (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    {F : Vertex a → J.Space → ℂ} (hF : ∀ w, AEStronglyMeasurable (F w) J.haar)
    (hf : ∀ w, ∀ᵐ x ∂J.haar, ‖F w x‖ ≤ 1) :
    ‖J.mixed a F - G.mixed a (fun w => F w ∘ π.induced)‖ ≤ width G a δ := by
  rw [norm_sub_rev]
  apply measurable_comparison (fun _ => π.induced) (fun _ => h.preserving) _ hF hf
  intro A hc hu
  rw [norm_sub_rev]
  exact h.compare hj hδ hb hc (fun w _ => hu w _) (fun _ _ => rfl)

#print axioms Model.uniform_face_measurable
#print axioms Upgrade.compare_measurable
end Promote
end Cyclic.Orders.Nil
end
