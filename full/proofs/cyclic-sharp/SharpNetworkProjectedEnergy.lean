import SharpNetworkEnergyAverage

/-! Retain all frequencies annihilating the next subtorus. Reduction
of a sixfold translation introduces no phase. Normalizing the base
introduces a single phase independent of the inner variable, so it
disappears before integrating over the extension. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false
variable {d N r s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) r}

namespace Flat
variable (h : p.Flat i)
include h

lemma track_translate (j : Primitive r s) (x : Extension G χ) (t : Torus r) (u : Torus s) :
    p.track i x (t + j.torus u) =
      p.signal (Ext.sectionRep x + slide G i t + slide G (i.comp j) u) := by
  have he := h.signal_reduce (Ext.sectionRep x) (Ext.rep t + j.re (Ext.rep u))
  rw [Ext.torus_add,Ext.torus_rep,← j.torus_real,Ext.torus_rep,smul_add,map_add] at he
  rw [track,← he,add_assoc]
  simp only [slide,Prod.mk_add_mk,add_zero,Primitive.comp_re,map_smul j.re]

lemma subaverage_norm (j : Primitive r s) (x : Extension G χ) (t : Torus r) :
    ‖∫ u, p.track i x (t + j.torus u) ∂haar s‖ =
      ‖p.projected (i.comp j) (Ext.sectionRep (x + Ext.lift (M G χ) (slide G i t)))‖ := by
  let y := x + Ext.lift (M G χ) (slide G i t)
  have he : Ext.lift (M G χ) (Ext.sectionRep x + slide G i t) =
      Ext.lift (M G χ) (Ext.sectionRep y) := by
    rw [map_add,Ext.lift_sectionRep,Ext.lift_sectionRep]
  obtain ⟨c,hc,hphase⟩ := h.section_phase he
  have hav : (∫ u, p.track i x (t + j.torus u) ∂haar s) =
      c * p.projected (i.comp j) (Ext.sectionRep y) := by
    rw [projected,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only
    rw [h.track_translate j]
    exact hphase (j.re ((6:ℝ) • Ext.rep u))
  rw [hav,norm_mul,hc,one_mul]

theorem projected_lower (hf : ∀ x, ‖f x‖ ≤ 1)
    (W : Finset (Z r)) (j : Primitive r s)
    (hW : ∀ k ∈ W, ∀ t, mFourier k (j.torus t) = 1) :
    ∑ k ∈ W, (∫ x, Last.power (p.track i) x k ∂Ext.μ (M G χ)) ≤
      p.projectedEnergy (i.comp j) := by
  let μ := Ext.μ (M G χ)
  let F := fun x : Extension G χ => ‖p.projected (i.comp j) (Ext.sectionRep x)‖^2
  let a := fun t => Ext.lift (M G χ) (slide G i t)
  have hm : Measurable F :=
    ((p.projected_meas _).comp (Ext.measurable_sectionRep _)).norm.pow_const _
  have hf' : Integrable F μ := Energy.projected_integrable p _ hf
  have ha : Measurable a := (Ext.measurable_lift _).comp (slide_meas i)
  have hi : Integrable (Function.uncurry fun t x => F (x+a t)) ((haar r).prod μ) :=
    Overlap.shifted_int hm hf' a ha
  have hshift (t) : (∫ x, F (x+a t) ∂μ) = ∫ x, F x ∂μ := by
    simp_rw [add_comm _ (a t)]
    exact integral_add_left_eq_self F _
  have he : (∫ x, ∫ t, F (x+a t) ∂haar r ∂μ) = p.projectedEnergy (i.comp j) := by
    rw [← integral_integral_swap hi]
    simp only [hshift,integral_const,probReal_univ,one_smul]
    rfl
  have hk (k : Z r) (_ : k ∈ W) :
      Integrable (fun x => Last.power (p.track i) x k) μ :=
    Energy.power_integrable (p.track_field i hf) k
  rw [← integral_finsetSum _ hk,← he]
  refine integral_mono (integrable_finsetSum _ hk) hi.integral_prod_right ?_
  intro x
  have hB := Energy.bessel_average (p.track_meas i).of_uncurry_left (p.track_bound i hf x) W j hW
  simp_rw [h.subaverage_norm j] at hB
  exact hB

#print axioms track_translate
#print axioms subaverage_norm
#print axioms projected_lower

end Flat
end Cyclic.Sharp.Vertical.Packet
end
