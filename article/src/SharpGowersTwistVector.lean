import SharpGowersTwistDefs

/-! The projective orbit on the Hilbert space of square-integrable sections. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}
variable {θ : Z d → ℂ} {f g : Vec d → ℂ}

abbrev Space (d : ℕ) := Lp ℂ 2 (haar d)

@[fun_prop] theorem e_measurable : Measurable Gowers.e := by unfold Gowers.e; fun_prop

@[fun_prop] theorem dot_measurable : Measurable (Function.uncurry (dot (d := d))) := by
  unfold Function.uncurry dot
  apply Finset.measurable_sum
  intro i _
  have h : Measurable (fun k : Z d => (k i : ℝ)) := measurable_of_countable _
  exact (h.comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

theorem normSq_nonneg (f : Vec d → ℂ) : 0 ≤ normSq f :=
  integral_nonneg fun _ => sq_nonneg _

theorem pair_self (f : Vec d → ℂ) : pair f f = ↑(normSq f) := by
  simp only [pair, normSq, Complex.conj_mul', ← Complex.ofReal_pow,integral_complex_ofReal]

namespace Conditions
variable (h : Conditions M B θ f)
include h

theorem measurable_shift :
    Measurable (fun q : Ext M × Torus d => shifted B q.1 f (Ext.rep q.2)) := by
  have hr := Ext.measurable_rep d
  have hx : Measurable (fun q : Ext M × Torus d => Ext.rep q.2) := hr.comp measurable_snd
  have hy : Measurable (fun q : Ext M × Torus d => Ext.rep q.1.base) :=
    hr.comp ((Ext.measurable_base M).comp measurable_fst)
  have hz : Measurable (fun q : Ext M × Torus d => q.1.label) :=
    (Ext.measurable_label M).comp measurable_fst
  have hm := h.measurable_pairing.comp (hy.prodMk hx)
  have hd := dot_measurable.comp (hz.prodMk hx)
  exact (e_measurable.comp (hm.add hd).neg).mul (h.measurable.comp (hx.add hy))

theorem memLp (s : Ext M) :
    MemLp (fun x => shifted B s f (Ext.rep x)) 2 (haar d) := by
  obtain ⟨C,hC⟩ := h.bounded
  have hmeas := h.measurable_shift.comp ((measurable_const (a := s)).prodMk
    (measurable_id (α := Torus d)))
  apply MemLp.of_bound hmeas.aestronglyMeasurable C
  exact Eventually.of_forall fun x => by
    change ‖action B (Ext.rep s.base) s.label f (Ext.rep x)‖ ≤ C
    rw [norm_action]; exact hC _

def vector (h : Conditions M B θ f) (s : Ext M) : Space d :=
  (h.memLp s).toLp _

theorem vector_ae (s : Ext M) :
    (fun x => h.vector s x) =ᵐ[haar d] fun x => shifted B s f (Ext.rep x) :=
  (h.memLp s).coeFn_toLp

theorem vector_pair (s : Ext M) (v : Space d) :
    ⟪h.vector s,v⟫_ℂ = ∫ x, conj (shifted B s f (Ext.rep x)) * v x ∂haar d := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.vector_ae s] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]

theorem vector_weak (v : Space d) : Measurable (fun s => ⟪h.vector s,v⟫_ℂ) := by
  simp only [h.vector_pair]
  have hm : Measurable (fun q : Ext M × Torus d => conj (shifted B q.1 f (Ext.rep q.2)) * v q.2) :=
    (continuous_star.measurable.comp h.measurable_shift).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem vector_inner (s t : Ext M) :
    ⟪h.vector s,h.vector t⟫_ℂ = pair (shifted B s f) (shifted B t f) := by
  rw [h.vector_pair, pair]
  exact integral_congr_ae (EventuallyEq.mul EventuallyEq.rfl (h.vector_ae t))

theorem vector_overlap (s t : Ext M) :
    ‖⟪h.vector s,h.vector t⟫_ℂ‖^2 = weight B f (s-t) := by
  rw [h.vector_inner,h.pair_difference]

theorem vector_norm (s : Ext M) : ‖h.vector s‖^2 = normSq f := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_pow]
  apply Eq.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (h.vector s)).symm
  rw [h.vector_inner,h.same_pair s h.shift h.shift,pair_self]

theorem vector_bound (hn : normSq f ≤ 1) (s : Ext M) : ‖h.vector s‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [h.vector_norm,one_pow]
  exact hn

theorem measurable_weight : Measurable (weight B f (M := M)) := by
  have he (s : Ext M) : weight B f s = ‖⟪h.vector s,h.vector 0⟫_ℂ‖^2 := by
    rw [h.vector_overlap,sub_zero]
  rw [funext he]
  exact (h.vector_weak _).norm.pow_const _

theorem weight_bound (hn : normSq f ≤ 1) (s : Ext M) : weight B f s ≤ 1 := by
  have he := h.vector_overlap s 0
  rw [sub_zero] at he
  rw [← he]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_one₀ (h.vector_bound hn s) (norm_nonneg _) (h.vector_bound hn 0))) _).trans_eq
  exact one_pow _

end Conditions
#print axioms Conditions.vector_overlap
#print axioms Conditions.vector_norm
#print axioms Conditions.vector_weak
end Cyclic.Sharp.Twist
