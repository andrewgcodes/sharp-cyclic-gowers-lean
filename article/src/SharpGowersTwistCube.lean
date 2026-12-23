import SharpGowersTwistVector
import SharpGowersTwistFourier
import SharpCoordExtGroup

/-! The derivative descends to the torus. Its autocorrelation loses only
a phase independent of the base point, which cancels in the square. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}
variable {θ : Z d → ℂ} {f g : Vec d → ℂ}


theorem mFourier_dot (k : Z d) (a : Vec d) :
    mFourier k (Ext.torus a) = Gowers.e (dot k a) := by
  rw [Gowers.e,dot,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
  simp only [mFourier,ContinuousMap.coe_mk]
  refine prod_congr rfl fun i _ => ?_
  change fourier (k i) (↑(a i) : UnitAddCircle) = _
  rw [fourier_coe_apply,Complex.ofReal_one,div_one,Complex.ofReal_mul,Complex.ofReal_intCast]
  congr 1
  ring

theorem weight_row (M : IMat d) (B : Vec d → Vec d → ℝ) (f : Vec d → ℂ) (t : Torus d) (k : Z d) :
    weight B f (Ext.mk M t k) = ‖mFourierCoeff (row B f t) k‖^2 := by
  have he : mFourierCoeff (row B f t) k = conj (pair (shifted B (Ext.mk M t k) f) f) := by
    rw [coeff_integral,pair,← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hk : mFourier k x = Gowers.e (dot k (Ext.rep x)) := by
      simpa using mFourier_dot k (Ext.rep x)
    dsimp only
    rw [map_mul,Complex.conj_conj,mFourier_neg,hk,shifted,Ext.mk_base,Ext.mk_label,
      action,neg_add,phase_add,← Gowers.e_neg, row,derivative]
    ring
  rw [weight, he, Complex.norm_conj]

theorem cube_formula (f : Vec d → ℂ) (x h a b : Vec d) :
    Gowers.cube (fun _ : Finset (Fin 3) => f) ![h,a,b] x =
      Gowers.delta b (Gowers.delta a (Gowers.delta h f)) x := by
  have he : ![h,a,b] = Fin.cons h (Fin.cons a (Fin.cons b (fun _ : Fin 0 => 0))) := by
    funext i; fin_cases i <;> rfl
  rw [he, ← Gowers.cube_delta, ← Gowers.cube_delta, ← Gowers.cube_delta,Gowers.cube_zero]

namespace Conditions
variable (h : Conditions M B θ f)
include h

theorem derivative_periodic (t : Vec d) : Periodic (derivative B f t) := by
  have e := h.periodic_pair h.shift (h.preserves t 0)
  have hr : derivative B f t = (fun x => conj (f x) * action B t 0 f x) := by
    funext x
    rw [derivative,action,dot_zero,add_zero,mul_comm _ (conj (f x))]
  rw [hr]; exact e

theorem row_measurable : Measurable (Function.uncurry (row B f)) := by
  unfold Function.uncurry row derivative
  have hm : Measurable fun z : Torus d × Torus d => B (Ext.rep z.1) (Ext.rep z.2) :=
    h.measurable_pairing.comp (((Ext.measurable_rep d).comp measurable_fst).prodMk
      ((Ext.measurable_rep d).comp measurable_snd))
  have ht : Measurable (fun z : Torus d × Torus d => Ext.rep z.1) :=
    (Ext.measurable_rep d).comp measurable_fst
  have hx : Measurable (fun z : Torus d × Torus d => Ext.rep z.2) :=
    (Ext.measurable_rep d).comp measurable_snd
  exact ((e_measurable.comp hm.neg).mul (h.measurable.comp (hx.add ht))).mul
    (continuous_star.measurable.comp (h.measurable.comp hx))

theorem row_meas (t : Torus d) : Measurable (row B f t) :=
  h.row_measurable.of_uncurry_left

theorem row_bound : ∃ C : ℝ, ∀ t x, ‖row B f t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.bounded
  have hc := (norm_nonneg _).trans (hC 0)
  refine ⟨C*C,fun t x => ?_⟩
  rw [row,derivative,norm_mul,norm_mul,Complex.norm_conj,phase_norm,one_mul]
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hc

theorem row_eval (t : Torus d) (x : Vec d) :
    row B f t (Ext.torus x) = derivative B f (Ext.rep t) x :=
  (h.derivative_periodic _).drop x

theorem row_diff (t a : Torus d) (x : Vec d) :
    conj (row B f t (Ext.torus x)) * row B f t (Ext.torus x + a) =
    Gowers.e (-B (Ext.rep t) (Ext.rep a)) *
      Gowers.delta (Ext.rep a) (Gowers.delta (Ext.rep t) f) x := by
  have he : Ext.torus x + a = Ext.torus (x + Ext.rep a) := by simp [Ext.torus_add]
  rw [he,h.row_eval,h.row_eval]
  simp only [derivative,h.add_right, neg_add,phase_add,Gowers.delta,map_mul,Complex.conj_conj]
  have hc := unit_cancel (phase_norm (-B (Ext.rep t) x))
  linear_combination Gowers.e (-B (Ext.rep t) (Ext.rep a)) * f x *
    conj (f (x+Ext.rep t)) * conj (f (x+Ext.rep a)) * f (x+Ext.rep a+Ext.rep t) * hc

theorem cube_row (t a b x : Torus d) :
    Gowers.cube (fun _ : Finset (Fin 3) => f) ![Ext.rep t,Ext.rep a,Ext.rep b] (Ext.rep x) =
    conj (conj (conj (row B f t x) * row B f t (x+a)) *
      (conj (row B f t (x+b)) * row B f t (x+b+a))) := by
  have h1 := h.row_diff t a (Ext.rep x)
  have h2 := h.row_diff t a (Ext.rep x+Ext.rep b)
  rw [Ext.torus_rep] at h1
  rw [Ext.torus_add, Ext.torus_rep,Ext.torus_rep] at h2
  rw [h1,h2,cube_formula,map_mul,Complex.conj_conj,map_mul]
  let D := Gowers.delta (Ext.rep a) (Gowers.delta (Ext.rep t) f)
  rw [Gowers.delta]
  linear_combination -D (Ext.rep x) * conj (D (Ext.rep x+Ext.rep b)) *
    unit_cancel (phase_norm (-B (Ext.rep t) (Ext.rep a)))

theorem cube_mean :
    cubeMean f = ↑(∫ t, moment B f t ∂haar d) := by
  obtain ⟨C,hC⟩ := h.row_bound
  rw [cubeMean, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [moment]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [h.cube_row,integral_conj, ac_square (h.row_meas t) (hC t),Complex.conj_ofReal]
  rfl

theorem weight_row_sum (t : Torus d) :
    HasSum (fun k : Z d => weight B f (Ext.mk M t k)) (∫ x, ‖row B f t x‖^2 ∂haar d) := by
  obtain ⟨C,hC⟩ := h.row_bound
  simp only [weight_row]
  exact torus_parseval (MemLp.of_bound (h.row_meas t).aestronglyMeasurable C
    (Eventually.of_forall (hC t)))

theorem weight_row_square (t : Torus d) :
    HasSum (fun k : Z d => weight B f (Ext.mk M t k)^2) (moment B f t) := by
  obtain ⟨C,hC⟩ := h.row_bound
  simp only [weight_row, ← pow_mul]
  exact fourth_moment (h.row_meas t) (hC t)

end Conditions
#print axioms Conditions.cube_mean
#print axioms Conditions.weight_row_square
end Cyclic.Sharp.Twist
