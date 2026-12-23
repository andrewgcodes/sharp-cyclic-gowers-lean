import SharpCoordModeSum

/-!
# A single top character
Two independent vertex pairs control each contribution by the square
of its L² mass. Only a finite-subsum estimate is required for extraction.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
open scoped BigOperators Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma weight_four_le (g : Vtx → ℂ) (hg : ∀ w, ‖g w‖ ≤ 1) :
    ‖weight g‖ ≤ (‖g ∅‖^2 * ‖g {0}‖^2 + ‖g {1}‖^2 * ‖g {0,1}‖^2)/2 := by
  let a : Vtx := ∅
  let b : Vtx := {0}
  let c : Vtx := {1}
  let e : Vtx := {0,1}
  have h := weight_subset g hg {a,b,c,e}
  rw [prod_insert (by decide : a ∉ ({b,c,e} : Finset Vtx)),
    prod_insert (by decide : b ∉ ({c,e} : Finset Vtx)),
    prod_insert (by decide : c ∉ ({e} : Finset Vtx)),prod_singleton] at h
  apply h.trans
  change _ ≤ (‖g a‖^2*‖g b‖^2+‖g c‖^2*‖g e‖^2)/2
  linarith only [sq_nonneg (‖g a‖*‖g b‖-‖g c‖*‖g e‖)]

theorem top_le (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    ‖topIntegral G f χ‖ ≤ topMass G f χ ^ 2 := by
  let pair := fun u v x => amp G f χ u x * amp G f χ v x
  have hi (u v) : Integrable (pair u v) (baseLaw G) :=
    amp_pair_integrable G f χ f.continuous hf u v
  let a : Vtx := ∅
  let b : Vtx := {0}
  let c : Vtx := {1}
  let e : Vtx := {0,1}
  have ha : (∫ x, pair a b x ∂baseLaw G) = topMass G f χ ^ 2 :=
    amp_pair G f χ f.continuous hf (by decide : a ≠ b)
  have hc : (∫ x, pair c e x ∂baseLaw G) = topMass G f χ ^ 2 :=
    amp_pair G f χ f.continuous hf (by decide : c ≠ e)
  rw [topIntegral_prod G f.continuous.measurable hf]
  apply (norm_integral_le_integral_norm _).trans
  have hm : ∀ x, ‖topWeight G f χ x‖ ≤ (pair a b x + pair c e x)/2 := fun x =>
    weight_four_le _ (fun _ => topMode_bound G hf _ _ _)
  apply (integral_mono (topWeight_integrable G f.continuous.measurable hf χ).norm
    (((hi a b).add (hi c e)).div_const 2) hm).trans
  rw [integral_div,integral_add' (hi a b) (hi c e),ha,hc]
  linarith

lemma topMass_nonneg (f : G.Space → ℂ) (χ : Z (count G 3)) : 0 ≤ topMass G f χ :=
  integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))

lemma rowMass_integrable (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) (χ : Z (count G 3)) :
    Integrable (fun a => rowMass G f χ (Ext.rep a)) (haar (count G 1)) := by
  have h := (continuous_rowMass G f χ f.continuous).measurable.comp
    (Ext.measurable_rep (count G 1))
  apply Integrable.of_bound h.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro a
  have hn : 0 ≤ rowMass G f χ (Ext.rep a) := integral_nonneg (fun _ => sq_nonneg _)
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg hn]
  exact rowMass_bound G f χ hf _

lemma rowMass_sum (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) (a : Horiz G)
    (T : Finset (Z (count G 3))) : ∑ χ ∈ T, rowMass G f χ a ≤ 1 := by
  have hi (χ : Z (count G 3)) :
      Integrable (fun x => ‖topMode G f a χ x‖^2) (haar (count G 2)) :=
    (((continuous_topMode G f.continuous χ).comp (continuous_const.prodMk continuous_id)).norm.pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold rowMass
  rw [← integral_finsetSum T (fun χ _ => hi χ)]
  apply le_trans (integral_mono (integrable_finsetSum T (fun χ _ => hi χ)) (integrable_const 1)
    (fun x => ?_))
  · simp
  exact ((topMode_parseval G f.continuous a x).summable.sum_le_tsum T
    (fun _ _ => sq_nonneg _)).trans (topMode_mass G f.continuous hf _ _)

theorem topMass_sum (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1)
    (T : Finset (Z (count G 3))) : ∑ χ ∈ T, topMass G f χ ≤ 1 := by
  have hi := rowMass_integrable G f hf
  change (∑ χ ∈ T, ∫ a, rowMass G f χ (Ext.rep a) ∂haar (count G 1)) ≤ _
  rw [← integral_finsetSum T (fun χ _ => hi χ)]
  exact (integral_mono (integrable_finsetSum T (fun χ _ => hi χ)) (integrable_const 1)
    (fun a => rowMass_sum G f hf (Ext.rep a) T)).trans (by simp)

theorem topMass_total (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑' χ, topMass G f χ) ≤ 1 :=
  le_of_tendsto ((summable_of_sum_le (c := 1) (f := topMass G f)
    (fun χ => topMass_nonneg G f χ) (topMass_sum G f hf)).hasSum)
    (Filter.Eventually.of_forall (topMass_sum G f hf))

lemma small_term {M x : ℝ} {n : ℕ} (hn : 2 ≤ n) (hm : 0 ≤ M)
    (hx : 0 ≤ x) (hx' : x < eps (3*n)) (hle : x ≤ M^2) : x ≤ eps (n+1) * M := by
  have h0 : 0 < eps (n+1) := by unfold eps; positivity
  have he : eps (3*n) ≤ eps (n+1)^2 := by
    rw [eps,eps,div_pow,one_pow,← pow_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  apply (sq_le_sq₀ hx (mul_nonneg h0.le hm)).mp
  rw [mul_pow,sq x]
  exact mul_le_mul (hx'.le.trans he) hle hx (sq_nonneg _)

theorem top_selection (f : Regular.Readout G) (hf : ∀ x, ‖f x‖ ≤ 1) {n : ℕ}
    (hn : 2 ≤ n) (h : eps n ≤ ‖Regular.fourth G f‖) :
    ∃ χ, eps (3*n) ≤ ‖topIntegral G f χ‖ := by
  by_contra! hc
  have hp : 0 < eps (n+1) := by unfold eps; positivity
  have hsmall (χ) : ‖topIntegral G f χ‖ ≤ eps (n+1) * topMass G f χ :=
    small_term hn (topMass_nonneg G f χ) (norm_nonneg _) (hc χ) (top_le G f hf χ)
  have hs : Summable (topMass G f) := summable_of_sum_le (c := 1)
    (fun χ => topMass_nonneg G f χ) (topMass_sum G f hf)
  have hle := (top_sum G f hf).norm_le_of_bounded (hs.hasSum.mul_left (eps (n+1))) hsmall
  have hb := h.trans (hle.trans (mul_le_of_le_one_right hp.le (topMass_total G f hf)))
  have hlt : eps (n+1) < eps n := by
    rw [eps,eps,pow_succ]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [show 0 < (2:ℝ)^n by positivity])
  exact hlt.not_ge hb

#print axioms top_le
#print axioms topMass_total
#print axioms top_selection
end Cyclic.Sharp.Vertical
