import SharpCoordModePair
import SharpRegularDefs

/-! Fourier extraction on the top layer. The absolute pointwise bound
uses only the two-vertex Parseval estimate, so it has no dimension loss. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
abbrev LowerArgs := Mask 1 (count G 1) × Mask 2 (count G 2)

def topFamily (f : G.Space → ℂ) (x : LowerArgs G) (w : Vtx) (z : Torus (count G 3)) :=
  f (Q G (realMask x.1 w) (mask x.2 w) z)
def topWeight (f : G.Space → ℂ) (χ : Z (count G 3)) (x : LowerArgs G) :=
  weight (fun w => topMode G f (realMask x.1 w) χ (mask x.2 w))

variable {f : G.Space → ℂ}

lemma topFamily_measurable (hf : Measurable f) (w : Vtx) :
    Measurable (fun p : LowerArgs G × Torus (count G 3) => topFamily G f p.1 w p.2) :=
  hf.comp ((continuous_Q G).measurable.comp
    (((measurable_realMask w).comp measurable_fst.fst).prodMk
      (((mask_continuous w).measurable.comp measurable_fst.snd).prodMk measurable_snd)))

lemma topFamily_bound (hb : ∀ x, ‖f x‖ ≤ 1) (x : LowerArgs G) (w : Vtx) (z) :
    ‖topFamily G f x w z‖ ≤ 1 := hb _

lemma weight_subset (g : Vtx → ℂ) (hg : ∀ w, ‖g w‖ ≤ 1) (S : Finset Vtx) :
    ‖weight g‖ ≤ ∏ w ∈ S, ‖g w‖ := by
  simp only [weight,norm_prod,Gowers.norm_twist]
  exact prod_le_prod_of_subset_of_le_one (subset_univ S) (fun _ _ => norm_nonneg _)
    (fun w _ _ => hg w)

lemma topWeight_bound (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) (x : LowerArgs G) :
    ‖topWeight G f χ x‖ ≤ 1 :=
  weight_bound _ (fun _ => topMode_bound G hb _ _ _)

lemma topWeight_integrable (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Integrable (topWeight G f χ) (baseLaw G) :=
  modes_integrable (f := topFamily G f) (topFamily_measurable G hf) (topFamily_bound G hb)
    (fun _ => χ)

lemma amp_sum (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) (w : Vtx) (x : LowerArgs G)
    (T : Finset (Z (count G 3))) : ∑ χ ∈ T, amp G f χ w x ≤ 1 :=
  ((topMode_parseval G hf (realMask x.1 w) (mask x.2 w)).summable.sum_le_tsum T
    (fun _ _ => sq_nonneg _)).trans (topMode_mass G hf hb _ _)

theorem topWeight_total (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (x : LowerArgs G) (T : Finset (Z (count G 3))) :
    ∑ χ ∈ T, ‖topWeight G f χ x‖ ≤ 1 := by
  let a : Vtx := ∅
  let b : Vtx := {0}
  have hpair (χ : Z (count G 3)) : ‖topWeight G f χ x‖ ≤
      (amp G f χ a x + amp G f χ b x)/2 := by
    let g := fun w => topMode G f (realMask x.1 w) χ (mask x.2 w)
    have h := weight_subset g (fun _ => topMode_bound G hb _ _ _) {a,b}
    rw [prod_insert (by decide : a ∉ ({b} : Finset Vtx)),prod_singleton] at h
    apply h.trans
    change ‖g a‖ * ‖g b‖ ≤ (‖g a‖^2 + ‖g b‖^2)/2
    linarith [sq_nonneg (‖g a‖ - ‖g b‖)]
  apply le_trans (sum_le_sum (fun χ _ => hpair χ))
  rw [← Finset.sum_div,sum_add_distrib]
  linarith [amp_sum G hf hb a x T,amp_sum G hf hb b x T]

lemma topIntegral_prod (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (χ : Z (count G 3)) :
    topIntegral G f χ = ∫ x, topWeight G f χ x ∂baseLaw G :=
  (integral_prod _ (topWeight_integrable G hf hb χ)).symm

lemma integral_topFamily (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => maskIntegral 3 (topFamily G f x)) (baseLaw G) := by
  have hm := maskIntegral_measurable (f := topFamily G f) (topFamily_measurable G hf) 3
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  have hx (b : Mask 3 (count G 3)) :
      ‖weight (fun w => topFamily G f x w (mask b w))‖ ≤ 1 :=
    weight_bound _ (fun w => topFamily_bound G hb x w _)
  unfold maskIntegral
  simpa [Measure.real_def] using (norm_integral_le_of_norm_le_const
    (μ := maskMeasure 3 (count G 3)) (Filter.Eventually.of_forall hx))

lemma fourth_eq (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Regular.fourth G f = ∫ x, maskIntegral 3 (topFamily G f x) ∂baseLaw G := by
  let R := fun q : Vtx → G.Space => weight (fun w => f (q w))
  have hm : Measurable R := weight_measurable (g := fun (q : Vtx → G.Space) w => f (q w))
      (fun w => f.continuous.measurable.comp (measurable_pi_apply w))
  have hr : Integrable R G.haarFour :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => weight_bound (fun w => f (q w)) (fun _ => hf _))
  rw [integral_prod _ (integral_topFamily G f.continuous.measurable hf)]
  exact integral_haarFour G R hr

theorem top_sum (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) :
    HasSum (topIntegral G f) (Regular.fourth G f) := by
  rw [fourth_eq G f hf]
  have h := mask_three_measure (μ := baseLaw G) (f := topFamily G f)
    (topFamily_measurable G f.continuous.measurable) (topFamily_bound G hf)
  refine h.congr_fun ?_
  intro χ
  exact (topIntegral_prod G f.continuous.measurable hf χ)

#print axioms topWeight_total
#print axioms top_sum
end Cyclic.Sharp.Vertical
