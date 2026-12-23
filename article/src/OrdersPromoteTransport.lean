import OrdersPromoteFiltration
import OrdersPromoteTruncate

/-! The reweighting is an isomorphism of unfiltered nilmanifolds.
The composite with a strict truncation has one-sided filteredness. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open MeasureTheory Module Sharp.Vertical
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d e j B k : ℕ} {G H : Model d} {J : Model e} {π : G.Hom H}
  {ρ : H.Hom J} (h : Upgrade G H j B π)
include h

lemma Upgrade.induced_bij : Function.Bijective π.induced := by
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := G.project_surjective x
    obtain ⟨b,rfl⟩ := G.project_surjective y
    rw [Model.Hom.induced_project,Model.Hom.induced_project,H.project_eq,Model.EquivMod,
      ← π.inv,← π.mul,h.lat] at he
    exact G.project_eq.mpr he
  intro y
  obtain ⟨a,rfl⟩ := H.project_surjective y
  obtain ⟨b,rfl⟩ := h.bij.2 a
  exact ⟨G.project b,rfl⟩

lemma Upgrade.lattice (x : Vec d) (hx : integral x) :
    ∃ y, integral y ∧ π.toFun y = x := by
  obtain ⟨y,rfl⟩ := h.bij.2 x
  exact ⟨y,(h.lat y).mp hx,rfl⟩

lemma Upgrade.readout (f : G.Readout) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : H.Readout, (∀ y, ‖g y‖ ≤ 1) ∧ ∀ x, g (π.induced x) = f x := by
  let p := (Equiv.ofBijective π.induced h.induced_bij).toHomeomorphOfContinuousClosed
    (π.continuous_induced h.cont) (π.continuous_induced h.cont).isClosedMap
  refine ⟨f.comp ⟨p.symm,p.symm.continuous⟩,fun _ => hf _,fun x => ?_⟩
  exact congrArg f (p.symm_apply_apply x)

theorem Upgrade.preserving : MeasurePreserving π.induced G.haar H.haar := by
  have hm := (π.continuous_induced h.cont).measurable
  have _ := Measure.isProbabilityMeasure_map (μ := G.haar) hm.aemeasurable
  refine ⟨hm,H.haar_unique _ ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := h.bij.2 x
  have hT := (H.continuous_leftAction (π.toFun y)).measurable
  have he : H.leftAction (π.toFun y) ∘ π.induced = π.induced ∘ G.leftAction y :=
    funext fun z => (π.induced_action y z).symm
  refine ⟨hT,?_⟩
  rw [Measure.map_map hT hm,he,← Measure.map_map hm (G.haar_invariant y).measurable,
    (G.haar_invariant y).map_eq]

lemma Upgrade.pairing {f : G.Readout} {g : H.Readout} (he : ∀ x, g (π.induced x) = f x)
    (A : H.Space → ℂ) (ha : Continuous A) :
    H.pairing g A = G.pairing f (A ∘ π.induced) := by
  have hc : Continuous (fun y => g y * conj (A y)) :=
    g.continuous.mul (Complex.continuous_conj.comp ha)
  unfold Model.pairing
  rw [← h.preserving.map_eq,integral_map h.preserving.measurable.aemeasurable
    hc.aestronglyMeasurable]
  simp only [he,Function.comp_apply]

theorem Upgrade.composite_layers (hr : Model.Strict ρ)
    (hc : Continuous (π.follow ρ).toFun) (i : ℕ) :
    (filtration G j B i).map ((π.follow ρ).logQ hc) = J.layerQ i := by
  apply realSpace_injective
  ext y
  have he := (π.follow ρ).log_mem_map hc (filtration G j B i) (J.exp y)
  rw [J.log_exp] at he
  rw [he,J.mem_layerQ,← J.exp_level y i]
  constructor
  · rintro ⟨x,hx,hxy⟩
    rw [← hxy]
    exact ρ.level _ _ ((h.level i _).mpr hx)
  intro hy
  obtain ⟨v,hv,he⟩ := hr.onto i _ hy
  obtain ⟨x,rfl⟩ := h.bij.2 v
  exact ⟨x,(h.level i _).mp hv,he⟩

lemma Upgrade.composite_kernel (hk : j ≤ k) (hj : 3 ≤ j)
    (hρ : ∀ x, ρ.toFun x = 0 ↔ H.level (k+1) x)
    (hc : Continuous (π.follow ρ).toFun) :
    ((π.follow ρ).logQ hc).ker ≤ G.faceSpace j B := by
  have he : ((π.follow ρ).logQ hc).ker = filtration G j B (k+1) :=
    (π.follow ρ).ker_logQ_eq hc (fun x => (hρ (π.toFun x)).trans (h.level _ _))
  rw [he,← face_eq G hj B]
  exact antitone G j B (by omega)

#print axioms Upgrade.readout
#print axioms Upgrade.composite_kernel
#print axioms Upgrade.composite_layers
end Cyclic.Orders.Nil.Promote
end
