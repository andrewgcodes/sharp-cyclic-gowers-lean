import SharpCoordModeDefs
import SharpShortBessel

/-! Continuity and square summability of the vertical Fourier coefficients. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord UnitAddTorus
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma torus_cont (k : ℕ) : Continuous (Ext.torus (d := k)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

lemma torus_open (k : ℕ) : IsOpenMap (Ext.torus (d := k)) :=
  IsOpenMap.piMap (A := fun _ : Fin k => ℝ) (B := fun _ => UnitAddCircle)
    (f := fun _ => (↑)) (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

lemma torus_onto (k : ℕ) : Function.Surjective (Ext.torus (d := k)) :=
  fun x => ⟨_,Ext.torus_rep x⟩

theorem continuous_Q :
    Continuous (fun z : Horiz G × Torus (count G 2) × Torus (count G 3) =>
      Q G z.1 z.2.1 z.2.2) := by
  have h0 : IsOpenMap (id : Horiz G → Horiz G) := fun u hu => by simpa using hu
  have hq := h0.prodMap
    ((torus_open (count G 2)).prodMap (torus_open (count G 3)))
  have h := hq.isQuotientMap
    (continuous_id.prodMap ((torus_cont _).prodMap (torus_cont _)))
    (Function.surjective_id.prodMap ((torus_onto _).prodMap (torus_onto _)))
  apply h.continuous_iff.mpr
  change Continuous (fun x : Horiz G × Middle G × Top G => Q G x.1 (Ext.torus x.2.1) (Ext.torus x.2.2))
  simp only [Q_torus]
  exact G.project_continuous.comp (split G).symm.toLinearMap.continuous_of_finiteDimensional

lemma continuous_Q_of {X : Type} [TopologicalSpace X] {a : X → Horiz G}
    {b : X → Torus (count G 2)} {c : X → Torus (count G 3)}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => Q G (a x) (b x) (c x)) :=
  (continuous_Q G).comp (ha.prodMk (hb.prodMk hc))

lemma continuous_coeff {k : ℕ} {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → Torus k → ℂ}
    (hf : Continuous (Function.uncurry f)) (χ : Z k) :
    Continuous (fun x => mFourierCoeff (f x) χ) := by
  have he : Continuous (Function.uncurry
      (fun x z => mFourier (-χ) z * f x z)) :=
    (((mFourier (-χ)).continuous.comp continuous_snd).mul hf)
  simpa only [Measure.restrict_univ,coeff_integral] using!
    continuous_parametric_integral_of_continuous (μ := haar k) he isCompact_univ

variable {f : G.Space → ℂ}

theorem continuous_topMode (hf : Continuous f) (χ : Z (count G 3)) :
    Continuous (fun x : Horiz G × Torus (count G 2) => topMode G f x.1 χ x.2) :=
  continuous_coeff (f := fun (x : Horiz G × Torus (count G 2)) z => f (Q G x.1 x.2 z))
    (hf.comp (continuous_Q_of G continuous_fst.fst continuous_fst.snd continuous_snd)) χ

theorem continuous_mode (hf : Continuous f) (l : Z (count G 2)) (χ : Z (count G 3)) :
    Continuous (fun a => mode G f a l χ) :=
  continuous_coeff (f := fun a x => topMode G f a χ x) (continuous_topMode G hf χ) l

theorem measurable_mode (hf : Continuous f) (χ : Z (count G 3)) :
    Measurable (fun x : Horiz G × Z (count G 2) => mode G f x.1 x.2 χ) :=
  measurable_from_prod_countable_left fun l => (continuous_mode G hf l χ).measurable

theorem measurable_modeNorm (hf : Continuous f) (χ : Z (count G 3)) :
    Measurable (modeNorm G f χ) := by
  let g : Horiz G × Z (count G 2) → ℂ := fun z => mode G f z.1 z.2 χ
  have hg : Measurable g := measurable_mode G hf χ
  have he : modeNorm G f χ = (fun z => ‖g z‖) ∘ Ext.sectionRep := rfl
  rw [he]
  exact hg.norm.comp (Ext.measurable_sectionRep (M G χ))

lemma coeff_bound {k : ℕ} {g : Torus k → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (l : Z k) :
    ‖mFourierCoeff g l‖ ≤ 1 := by
  rw [coeff_integral]
  have hb (x : Torus k) : ‖mFourier (-l) x * g x‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (((mFourier (-l)).norm_coe_le_norm x).trans_eq mFourier_norm)
      (norm_nonneg _) (hg x)
  simpa using norm_integral_le_of_norm_le_const (μ := haar k)
    (f := fun x => mFourier (-l) x * g x) (Filter.Eventually.of_forall hb)

lemma topMode_bound (hb : ∀ x, ‖f x‖ ≤ 1) (a : Horiz G) (χ : Z (count G 3))
    (x : Torus (count G 2)) : ‖topMode G f a χ x‖ ≤ 1 :=
  coeff_bound (g := fun z => f (Q G a x z)) (fun _ => hb _) χ

lemma mode_bound (hb : ∀ x, ‖f x‖ ≤ 1) (a : Horiz G)
    (l : Z (count G 2)) (χ : Z (count G 3)) : ‖mode G f a l χ‖ ≤ 1 :=
  coeff_bound (topMode_bound G hb a χ) l

lemma topMode_parseval (hf : Continuous f) (a : Horiz G) (x : Torus (count G 2)) :
    HasSum (fun χ => ‖topMode G f a χ x‖^2)
      (∫ z, ‖f (Q G a x z)‖^2 ∂haar (count G 3)) :=
  torus_parseval (f := fun z => f (Q G a x z))
    ((hf.comp (continuous_Q_of G continuous_const continuous_const continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

lemma mode_parseval (hf : Continuous f) (a : Horiz G) (χ : Z (count G 3)) :
    HasSum (fun l => ‖mode G f a l χ‖^2)
      (∫ x, ‖topMode G f a χ x‖^2 ∂haar (count G 2)) :=
  torus_parseval (f := topMode G f a χ)
    (((continuous_topMode G hf χ).comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

lemma square_bound {k : ℕ} {g : Torus k → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    (∫ x, ‖g x‖^2 ∂haar k) ≤ 1 := by
  apply le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (integrable_const (1:ℝ)) (Filter.Eventually.of_forall (fun x => ?_)))
  · simp
  exact (pow_le_pow_left₀ (norm_nonneg _) (hg x) 2).trans_eq (one_pow _)

lemma mode_mass (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (a : Horiz G) (χ : Z (count G 3)) :
    (∑' l, ‖mode G f a l χ‖^2) ≤ 1 :=
  (mode_parseval G hf a χ).tsum_eq.le.trans (square_bound (topMode_bound G hb a χ))

lemma topMode_mass (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (a : Horiz G) (x : Torus (count G 2)) :
    (∑' χ, ‖topMode G f a χ x‖^2) ≤ 1 :=
  (topMode_parseval G hf a x).tsum_eq.le.trans
    (square_bound (g := fun z => f (Q G a x z)) (fun _ => hb _))

#print axioms continuous_Q
#print axioms continuous_mode
#print axioms measurable_modeNorm
#print axioms mode_mass
end Cyclic.Sharp.Vertical
