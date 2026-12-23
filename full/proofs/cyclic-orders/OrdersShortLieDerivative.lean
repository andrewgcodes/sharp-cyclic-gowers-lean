import OrdersLayersLie
import OrdersCoordAdjoint

/-! The derivative of the adjoint action is the previously constructed
rational bracket after extension of scalars. Rescale the mixed terms
in the logarithmic product jointly in both inputs, so that the first
input is allowed to vary along the adjoint curve. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Filter Topology
open scoped Classical
set_option autoImplicit false
variable {d n : ℕ}

namespace LieCalc

theorem joint_factor {w : Fin d → ℕ} {f} (hf : Cross w n f) :
    ∃ P : ℝ → Vec d → Vec d → ℝ,
      Continuous (fun z : ℝ × Vec d × Vec d => P z.1 z.2.1 z.2.2) ∧
      ∀ (t : ℝ) x y, f (t • x) (t • y) = t^2 * P t x y := by
  induction hf with
  | zero => exact ⟨fun _ _ _ => 0,continuous_const,fun _ _ _ => (mul_zero _).symm⟩
  | pair i j =>
    refine ⟨fun _ x y => x i*y j,by fun_prop,?_⟩
    intro t x y
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  | left i _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨fun t x y => t*x i*P t x y,
      by apply Continuous.mul; · fun_prop
         exact hP,?_⟩
    intro t x y
    simp only [Pi.smul_apply,smul_eq_mul,h]
    ring
  | right i _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨fun t x y => t*y i*P t x y,
      by apply Continuous.mul; · fun_prop
         exact hP,?_⟩
    intro t x y
    simp only [Pi.smul_apply,smul_eq_mul,h]
    ring
  | scale q _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨fun t x y => (q:ℝ)*P t x y,continuous_const.mul hP,?_⟩
    intro t x y
    simp only [h]; ring
  | add _ _ ih ig =>
    obtain ⟨P,hP,h⟩ := ih
    obtain ⟨Q,hQ,g⟩ := ig
    exact ⟨fun t x y => P t x y + Q t x y,hP.add hQ,fun t x y => by simp only [h,g,mul_add]⟩
  | mono _ _ ih => exact ih

end LieCalc

namespace Model
variable (G : Model d)

theorem bracket_joint :
    ∃ P : ℝ → Vec d → Vec d → Vec d,
      Continuous (fun z : ℝ × Vec d × Vec d => P z.1 z.2.1 z.2.2) ∧
      (∀ x y, (2:ℝ) • P 0 x y = extendC G.bracketQ x y) ∧
      ∀ (t : ℝ) x y, G.logMul (t • x) (t • y) - t • (x+y) = t^2 • P t x y := by
  choose p hp he using fun i => LieCalc.joint_factor (G.logMul_law i)
  let P := fun t x y i => p i t x y
  have h (t : ℝ) (x y : Vec d) : G.logMul (t • x) (t • y) - t • (x+y) = t^2 • P t x y := by
    rw [smul_add]
    exact funext fun i => he i t x y
  refine ⟨P,continuous_pi hp,?_,h⟩
  intro x y
  obtain ⟨q,hq,hq₀,hq'⟩ := G.bracket_ray x y
  have hc : Continuous (fun t => P t x y) :=
    (continuous_pi hp).comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hz : P 0 x y = q 0 := by
    funext i
    refine BCH.continuous_zero ((continuous_apply i).comp hc) ((continuous_apply i).comp hq) ?_
    intro t ht
    exact congrFun ((smul_right_inj (pow_ne_zero 2 ht)).mp ((h t x y).symm.trans (hq' t))) i
  rw [hz,hq₀]

@[simp] lemma adj_at_zero (x : Vec d) : G.adj 0 x = x := by simp [adj_apply]

lemma adj_shift (x y : Vec d) : G.logMul (G.adj (G.exp x) y) x = G.logMul x y := by
  rw [logMul,adj_apply,exp_log,G.inv_mul_cancel_right]
  rfl

theorem adj_deriv (x y : Vec d) :
    HasDerivAt (fun t : ℝ => G.adj (G.exp (t • x)) y) (extendC G.bracketQ x y) 0 := by
  obtain ⟨P,hp,h₀,h⟩ := G.bracket_joint
  let A (t : ℝ) := G.adj (G.exp (t • x)) y
  have hA : Continuous A := by
    have hx := G.smooth_exp.continuous.comp (continuous_id.smul continuous_const :
      Continuous (fun t : ℝ => t • x))
    unfold A
    simp only [adj_apply]
    exact G.smooth_log.continuous.comp (G.continuous_mul.comp
      ((G.continuous_mul.comp (hx.prodMk continuous_const)).prodMk (G.continuous_inv.comp hx)))
  let D := fun t => P t x y - P t (A t) x
  have hD : Continuous D := (hp.comp (continuous_id.prodMk
    (continuous_const.prodMk continuous_const))).sub (hp.comp
      (continuous_id.prodMk (hA.prodMk continuous_const)))
  have ha : A 0 = y := by simp [A]
  have hd : D 0 = extendC G.bracketQ x y := by
    unfold D
    rw [ha,← smul_right_inj (by norm_num : (2:ℝ) ≠ 0),smul_sub,h₀,h₀,
      G.bracket_skew y x,sub_neg_eq_add,two_smul]
  change HasDerivAt A _ _
  rw [hasDerivAt_iff_tendsto_slope_zero,← hd]
  refine hD.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [zero_add,ha]
  have hl := h t (A t) x
  have hs : G.logMul (t • A t) (t • x) = G.logMul (t • x) (t • y) := by
    unfold A
    rw [← map_smul,G.adj_shift]
  rw [hs] at hl
  have ht₂ : t • (A t - y) = t^2 • D t := by
    unfold D
    rw [smul_sub,smul_sub,← h t x y,← hl]
    simp only [smul_add]
    abel
  have he : A t - y = t • D t := by
    apply (smul_right_inj ht').mp
    rw [ht₂,smul_smul,sq]
  rw [he,inv_smul_smul₀ ht']

#print axioms bracket_joint
#print axioms adj_deriv
end Model
end Cyclic.Orders.Nil
end
