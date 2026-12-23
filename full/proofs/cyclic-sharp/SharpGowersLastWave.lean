import SharpGowersLastField

/-! Fourier expansion of a cross-correlation on the compact fibre.
The conjugated translated term gives the negative frequency. -/
noncomputable section
open MeasureTheory Filter UnitAddTorus
open scoped ENNReal ComplexConjugate
namespace Cyclic.Sharp.Last
set_option autoImplicit false
variable {E : Type} [MeasurableSpace E] {r : ℕ}
variable {m : Measure E} {F G : E → Torus r → ℂ}


theorem integrate_test {I : Type} [Countable I] {a : I → ℂ} {k : I → Z r}
    {f g : Torus r → ℂ} (ha : Summable (fun i => ‖a i‖))
    (hf : ∀ w, HasSum (fun i => a i * mFourier (k i) w) (f w))
    (hg : Measurable g) (hb : ∀ w, ‖g w‖ ≤ 1) :
    HasSum (fun i => a i * ∫ w, mFourier (k i) w * g w ∂haar r)
      (∫ w, f w * g w ∂haar r) := by
  have he := hasSum_integral_of_dominated_convergence (μ := haar r)
    (f := fun w => f w * g w) (F := fun i w => a i * (mFourier (k i) w * g w))
    (fun i _ => ‖a i‖) (fun i =>
      (measurable_const.mul ((mFourier _).continuous.measurable.mul hg)).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun w => by
      rw [norm_mul,norm_mul,Twist.m_norm,one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _))
    (Eventually.of_forall fun _ => ha) (integrable_const _)
    (Eventually.of_forall fun w => ((hf w).mul_right (g w)).congr_fun (fun _ => (mul_assoc _ _ _).symm))
  simpa only [integral_const_mul] using he

namespace Field
variable (hF : Field m F) (hG : Field m G)
include hF hG

theorem wave_series (x : E) (w : Torus r) :
    HasSum (fun i => cross F G x i * mFourier (-i) w) (wave F G w x) := by
  have hm : Measurable (fun v => G x (v+w)) :=
    (hG.slice x).comp (measurable_id.add measurable_const)
  have ht : MemLp (fun v => G x (v+w)) 2 (haar r) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (fun v => hG.unit _ _))
  have he := Lifted.torus_pair ht (hF.memLp x)
  rw [wave,show (fun v => F x v * conj (G x (v+w))) =
    (fun v => conj (G x (v+w)) * F x v) from funext fun v => mul_comm _ _]
  refine he.congr_fun fun i => ?_
  rw [Lifted.torus_shift_coeff,cross,map_mul,mFourier_neg]
  ring

theorem conj_wave_series (x : E) (w : Torus r) :
    HasSum (fun i => conj (cross F G x i) * mFourier i w) (conj (wave F G w x)) := by
  refine (Complex.hasSum_conj'.mpr (hF.wave_series hG x w)).congr_fun fun i => ?_
  rw [map_mul,mFourier_neg,Complex.conj_conj]

theorem wave_bound (w : Torus r) (x : E) : ‖wave F G w x‖ ≤ envelope F G x := by
  rw [← (hF.wave_series hG x w).tsum_eq]
  apply le_trans (norm_tsum_le_tsum_norm (hF.wave_series hG x w).summable.norm)
  simp only [norm_mul,Twist.m_norm,mul_one]
  exact (hF.cross_bound hG x).2

theorem wave_unit (w : Torus r) (x : E) : ‖wave F G w x‖ ≤ 1 :=
  (hF.wave_bound hG w x).trans (hF.envelope_le hG x)

theorem wave_coeff (x : E) (k : Z r) :
    (∫ w, mFourier k w * wave F G w x ∂haar r) = cross F G x k := by
  have he := integrate_test (k := fun i => -i) (hF.cross_bound hG x).1
    (hF.wave_series hG x) (mFourier k).continuous.measurable (fun w => (Twist.m_norm k w).le)
  rw [show (fun w => mFourier k w * wave F G w x) =
    (fun w => wave F G w x * mFourier k w) from funext fun _ => mul_comm _ _]
  apply he.tsum_eq.symm.trans
  simp only [← mFourier_add,torus_integral_char,neg_add_eq_zero,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single k (fun i hi => if_neg hi),if_pos rfl]

end Field
#print axioms Field.wave_series
#print axioms Field.wave_coeff
end Cyclic.Sharp.Last
