import SharpCoordMode
import SharpDescentMaskIntegral

/-! Pairwise uniformity at distinct vertices of every positive-degree mask.
The coordinates of the two iid base translations are the empty face and
any singleton face that separates the vertices. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
open scoped Classical
set_option autoImplicit false
variable {k d : ℕ} {u v : Vtx}

def pairVertex (k d : ℕ) (u v : Vtx) : Mask k d →+ Torus d × Torus d :=
  (atVertex k d u).prod (atVertex k d v)

lemma mask_single (u : Vtx) (i : Coeff k) (x : Torus d) :
    mask (Pi.single i x) u = if i.val ⊆ u then x else 0 := by
  rw [mask,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma pairVertex_onto (hk : 1 ≤ k) (h : u ≠ v) (d : ℕ) :
    Function.Surjective (pairVertex k d u v) := by
  have aux {s t : Vtx} (h : ¬ s ⊆ t) (x y : Torus d) :
      ∃ z : Mask k d, mask z s = x ∧ mask z t = y := by
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
    let a : Coeff k := ⟨∅,by simp⟩
    let b : Coeff k := ⟨{i},by simpa using hk⟩
    have he (w : Vtx) (p q : Mask k d) : mask (p+q) w = mask p w + mask q w :=
      map_add (atVertex k d w) p q
    refine ⟨Pi.single a y + Pi.single b (x-y),?_⟩
    simp only [he,mask_single,a,b,empty_subset,if_true,singleton_subset_iff,hi,hj,if_false,
      add_sub_cancel,add_zero,and_self]
  rintro ⟨x,y⟩
  by_cases h' : u ⊆ v
  · obtain ⟨z,hz,hz'⟩ := aux (s := v) (t := u) (fun e => h (Finset.Subset.antisymm h' e)) y x
    exact ⟨z,Prod.ext hz' hz⟩
  obtain ⟨z,hz,hz'⟩ := aux h' x y
  exact ⟨z,Prod.ext hz hz'⟩

theorem mask_pair_preserving (hk : 1 ≤ k) (h : u ≠ v) (d : ℕ) :
    MeasurePreserving (fun z : Mask k d => (mask z u,mask z v)) (maskMeasure k d)
      ((haar d).prod (haar d)) := by
  let : BorelSpace (Mask k d) := Pi.borelSpace (X := fun _ : Coeff k => Torus d)
  let : Measure.IsAddHaarMeasure (maskMeasure k d) :=
    Measure.pi.isAddHaarMeasure (fun _ : Coeff k => haar d)
  let : Measure.IsAddHaarMeasure ((haar d).prod (haar d)) := Measure.prod.instIsAddHaarMeasure _ _
  have hc : Continuous (pairVertex k d u v) :=
    (mask_continuous u).prodMk (mask_continuous v)
  let : Measure.IsAddHaarMeasure ((maskMeasure k d).map (pairVertex k d u v)) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ _ hc (pairVertex_onto hk h d)
  let : IsProbabilityMeasure ((maskMeasure k d).map (pairVertex k d u v)) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  exact ⟨hc.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure
    ((maskMeasure k d).map (pairVertex k d u v)) _⟩

theorem mask_pair_integral (hk : 1 ≤ k) (h : u ≠ v) {f g : Torus d → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫ z, f (mask z u) * g (mask z v) ∂maskMeasure k d) =
      (∫ x, f x ∂haar d) * ∫ y, g y ∂haar d := by
  let F := fun z : Torus d × Torus d => f z.1 * g z.2
  have hm : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hp := mask_pair_preserving hk h d
  have he := integral_map hp.aemeasurable (hm.aestronglyMeasurable (μ := _))
  rw [hp.map_eq] at he
  exact he.symm.trans (integral_prod_mul f g)

variable (G : Model d) (f : G.Space → ℂ) (χ : Z (count G 3))

def rowMass (a : Horiz G) := ∫ x, ‖topMode G f a χ x‖^2 ∂haar (count G 2)

lemma rowMass_shift (a : Horiz G) (n : Z (count G 1)) :
    rowMass G f χ (a+realZ n) = rowMass G f χ a := by
  simp only [rowMass,topMode_shift_norm]
  exact integral_add_left_eq_self (fun x => ‖topMode G f a χ x‖^2) _

lemma rowMass_torus (a : Horiz G) : rowMass G f χ (Ext.rep (Ext.torus a)) = rowMass G f χ a := by
  have h := rowMass_shift G f χ (Ext.rep (Ext.torus a)) (Ext.floorTuple a)
  have e : Ext.rep (Ext.torus a) + realZ (Ext.floorTuple a) = a := by
    ext i
    rw [Pi.add_apply,Ext.rep_torus,realZ,sub_add_cancel]
  rw [e] at h
  exact h.symm

lemma continuous_rowMass (hf : Continuous f) : Continuous (rowMass G f χ) := by
  have h : Continuous (Function.uncurry (fun a x => ‖topMode G f a χ x‖^2)) :=
    (continuous_topMode G hf χ).norm.pow 2
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := haar (count G 2)) h isCompact_univ

lemma rowMass_bound (hb : ∀ x, ‖f x‖ ≤ 1) (a : Horiz G) : rowMass G f χ a ≤ 1 :=
  square_bound (topMode_bound G hb a χ)

def amp (w : Vtx) (x : Mask 1 (count G 1) × Mask 2 (count G 2)) :=
  ‖topMode G f (realMask x.1 w) χ (mask x.2 w)‖^2

abbrev baseLaw := (maskMeasure 1 (count G 1)).prod (maskMeasure 2 (count G 2))

lemma measurable_amp (hf : Continuous f) (w : Vtx) : Measurable (amp G f χ w) :=
  ((continuous_topMode G hf χ).measurable.comp
    (((measurable_realMask w).comp measurable_fst).prodMk
      ((mask_continuous w).measurable.comp measurable_snd))).norm.pow_const _

lemma amp_bound (hb : ∀ x, ‖f x‖ ≤ 1) (w : Vtx) (x) : amp G f χ w x ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _) (topMode_bound G hb _ χ _) 2).trans_eq (one_pow _)

lemma amp_pair_integrable (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) (u v : Vtx) :
    Integrable (fun x => amp G f χ u x * amp G f χ v x) (baseLaw G) := by
  apply Integrable.of_bound ((measurable_amp G f χ hf u).mul
    (measurable_amp G f χ hf v)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  have hu : 0 ≤ amp G f χ u x := sq_nonneg _
  have hv : 0 ≤ amp G f χ v x := sq_nonneg _
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu hv)]
  exact mul_le_one₀ (amp_bound G f χ hb u _) hv (amp_bound G f χ hb v _)

lemma amp_pair (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) (huv : u ≠ v) :
    (∫ x, amp G f χ u x * amp G f χ v x ∂baseLaw G) = topMass G f χ ^ 2 := by
  rw [integral_prod _ (amp_pair_integrable G f χ hf hb u v),sq]
  let g := fun z => rowMass G f χ (Ext.rep z)
  have hm : Measurable g :=
    (continuous_rowMass G f χ hf).measurable.comp (Ext.measurable_rep _)
  apply Eq.trans _ (mask_pair_integral le_rfl huv hm hm)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  have hh (w : Vtx) : Measurable (fun b => ‖topMode G f (realMask a w) χ b‖^2) :=
    (((continuous_topMode G hf χ).comp
      (continuous_const.prodMk continuous_id)).norm.pow 2).measurable
  have h := mask_pair_integral (by decide : 1 ≤ 2) huv (hh u) (hh v)
  have he (w : Vtx) : g (mask a w) = rowMass G f χ (realMask a w) := by
    rw [← torus_realMask]; exact rowMass_torus G f χ _
  dsimp only
  rw [he,he]
  exact h

#print axioms mask_pair_preserving
#print axioms amp_pair
end Cyclic.Sharp.Vertical
