import SharpDescentMaskMarginal
import SharpShortApprox

/-! Fourier extraction for measurable bounded vertical tests. The
vertex inputs are arbitrary and may therefore include shifts depending
on all lower-layer parameters. The sums are unconditionally convergent. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {d k : ℕ}

lemma approx_input {f : Torus d → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Z d)) (c : Poly d), (∀ x, ‖trig S c x‖ ≤ 1) ∧
      (∫ x, ‖f x - trig S c x‖ ∂haar d) ≤ ε ∧
      (∫ x, ‖f x - trig S c x‖^2 ∂haar d) ≤ ε^2 := by
  let η := min ε (ε^2/2)
  have hp : 0 < η/2 := by unfold η; positivity
  obtain ⟨g,hg,hg',hfg,_⟩ := Assembly.bounded_approx hf hb hp
  obtain ⟨S,c,hc,hgc⟩ := trig_approx g hg hg' hp
  let p := trig S c
  have hi : Integrable f (haar d) := (Assembly.mem_square hf hb).integrable (by norm_num)
  have hj : Integrable g (haar d) := (Assembly.mem_square hg.measurable hg').integrable (by norm_num)
  have hk : Integrable p (haar d) :=
    (Assembly.mem_square (trig_continuous _ _).measurable hc).integrable (by norm_num)
  have he : (∫ x, ‖f x-p x‖ ∂haar d) ≤ η := by
    apply le_trans (integral_mono (hi.sub hk).norm ((hi.sub hj).norm.add (integrable_const (η/2)))
      (fun x => (norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (p x)).trans
        (add_le_add le_rfl (hgc x))))
    simp only [Pi.add_apply]
    rw [integral_add (hi.sub hj).norm (integrable_const (η/2))]
    simp only [integral_const,probReal_univ,one_smul,Pi.sub_apply]
    linarith only [hfg]
  refine ⟨S,c,hc,he.trans (min_le_left _ _),?_⟩
  refine le_trans ?_ (show 2*η ≤ ε^2 by unfold η; linarith only [min_le_right ε (ε^2/2)])
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.sub hk).norm.const_mul _)
  filter_upwards with x
  change ‖f x - p x‖^2 ≤ 2*‖f x - p x‖
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add (hb x) (hc x)).trans_eq (by norm_num))) (norm_nonneg _)

theorem mask_hasSum (hk : 2 ≤ k) {f : Vtx → Torus d → ℂ} (hf : UnitFamily f) :
    HasSum (fun q : Labels k d => modes f q.val) (maskIntegral k f) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η := ε/64
  have hη : 0 < η := by unfold η; positivity
  choose S c hb he hsq using fun w => approx_input (hf.1 w) (hf.2 w) hη
  have hg : UnitFamily (field S c) := ⟨fun _ => (trig_continuous _ _).measurable,hb⟩
  refine ⟨tuples k S,?_⟩
  intro U hU
  rw [dist_eq_norm_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (maskIntegral k (field S c)) _).trans_lt
  have hs := sums_close hk hη.le hf hg hsq U
  rw [finite_complete S c U hU] at hs
  have hi := integral_close k hf hg he
  rw [norm_sub_rev] at hi
  exact (add_le_add hs hi).trans_lt (by unfold η; linarith)

def constantLabels (d : ℕ) : Z d ≃ Labels 3 d where
  toFun m := ⟨fun _ => m,constant_survives m⟩
  invFun q := q.val univ
  left_inv _ := rfl
  right_inv q := Subtype.ext (funext fun w => (survives_three.mp q.property w).symm)

abbrev AffineLabels (d : ℕ) := {q : Vtx → Z d // Gowers.Affine q}

def affineLabels (d : ℕ) : AffineLabels d ≃ Labels 2 d where
  toFun q := ⟨q.val,survives_two.mpr q.property⟩
  invFun q := ⟨q.val,survives_two.mp q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mask_three {f : Vtx → Torus d → ℂ} (hf : ∀ w, Measurable (f w))
    (hb : ∀ w x, ‖f w x‖ ≤ 1) :
    HasSum (fun m : Z d => modes f (fun _ => m)) (maskIntegral 3 f) :=
  ((constantLabels d).hasSum_iff (f := fun q : Labels 3 d => modes f q.val)).mpr
    (mask_hasSum (k := 3) (f := f) (by decide) ⟨hf,hb⟩)

theorem mask_two {f : Vtx → Torus d → ℂ} (hf : ∀ w, Measurable (f w))
    (hb : ∀ w x, ‖f w x‖ ≤ 1) :
    HasSum (fun q : AffineLabels d => modes f q.val) (maskIntegral 2 f) :=
  ((affineLabels d).hasSum_iff (f := fun q : Labels 2 d => modes f q.val)).mpr
    (mask_hasSum (k := 2) (f := f) le_rfl ⟨hf,hb⟩)

#print axioms mask_hasSum
#print axioms mask_three
#print axioms mask_two

end Cyclic.Sharp.Vertical
