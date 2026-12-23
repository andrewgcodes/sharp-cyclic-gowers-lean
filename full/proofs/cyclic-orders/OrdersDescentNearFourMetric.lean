import OrdersDescentNearFourPack
import OrdersDescentNearFourInterpolation
import OrdersControlQuantShift

/-! Uniform estimates for undoing the bounded site translations.
Only the one-site model enters the Lipschitz estimate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Align
open Nil.Period
set_option autoImplicit false
variable {r s d m : ℕ} {U R : ℝ} {G : Nil.Model d}

lemma undo (hs : G.step = 3) (hu : 2 ≤ U) (hc : G.ChartBound U)
    {a : Vec d} (ha : ‖G.inv a‖ ≤ U) (x y : Vec d) :
    G.dist x y ≤ U^26 * G.dist (G.mul a x) (G.mul a y) := by
  let δ := G.dist (G.mul a x) (G.mul a y)
  have hδ : 0 ≤ δ := G.dist_nonneg _ _
  have hU := hc.one
  have h₀ := zero_le_one.trans hU
  have hd : G.StepBound (U^5) := by simpa only [hs] using hc.stepBound
  by_cases h : U^5*δ < 1
  · obtain ⟨b,hb,hle⟩ := hd.displacement (x:=G.mul a x) (y:=G.mul a y) h
    have he := hb.mul_left (G.inv a)
    rw [G.inv_mul_cancel] at he
    let z := G.mul (G.mul (G.inv a) b) a
    have hz : G.EquivMod (G.mul z x) y := by
      simpa only [z,G.assoc] using he
    have hm : ‖z‖ ≤ U^21 * ‖b‖ := by
      have hh := Quant.displacement hc (norm_nonneg b) (x:=G.inv a) (y:=G.inv a) (z:=b)
        ⟨ha,ha,by rw [sub_self,norm_zero]; positivity⟩
        ⟨(hle.trans h.le).trans hU,by simpa using h₀,by
          rw [sub_zero]; exact le_mul_of_one_le_left (norm_nonneg b) hU⟩
      rwa [G.inv_inv,hs,show Quant.degree 3 = 21 by decide] at hh
    rw [G.dist_congr (.refl _) hz.symm]
    refine (G.dist_step _ _).trans (hm.trans ?_)
    rw [show 26 = 21+5 from rfl,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  apply (Probe.diameter _ _ _).trans
  change 2 ≤ U^26*δ
  rw [show 26 = 21+5 from rfl,pow_add,mul_assoc]
  exact (hu.trans (le_self_pow₀ hU (show 21 ≠ 0 by decide))).trans
    (le_mul_of_one_le_right (by positivity) (le_of_not_gt h))

structure Control (B : ShearHom r s) (U : ℝ) : Prop where
  two : 2 ≤ U
  chart : ((shear r s).model 1).ChartBound U
  bound : ∀ v, ‖((shear r s).model 1).inv (offset B v)‖ ≤ U

theorem control :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {r s : ℕ} (B : ShearHom r s) {R : ℝ},
      2 ≤ R → ((shear r s).dim 1:ℝ) ≤ R → (Fintype.card (Letter r s):ℝ) ≤ R →
      Control B (R^e) := by
  obtain ⟨a,ha,H⟩ := Pattern.chart_bound
  refine ⟨a+(a+4)*4,by omega,?_⟩
  intro r s B R hR hd hi
  have hR₁ : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  obtain ⟨hc,_,hdec⟩ := H (shear r s) 1 hR hd hi
  have h₁ : R^a ≤ R^(a+(a+4)*4) := pow_le_pow_right₀ hR₁ (by omega)
  refine ⟨(hR.trans (le_self_pow₀ hR₁ (by omega))).trans h₁, hc.mono h₁, fun v => ?_⟩
  let x := (shear r s).pack 1 (fun _ => left (B.B (-frac v)))
  have hx : ‖x‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hp.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (left_bound B v _ _).trans hR
  have hdec' := hdec R hR₁ x 0 hx (by simpa using hp.le)
  rw [Nil.Raw.decode_zero,sub_zero,sub_zero] at hdec'
  have h₀ : ‖offset B v‖ ≤ R^(a+4) := by
    refine hdec'.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
    rw [pow_add,mul_assoc,← pow_succ]
  refine (hc.inv_bound _ (one_le_pow₀ hR₁) _ h₀).trans_eq ?_
  rw [Pattern.step,pow_add R a ((a+4)*4),pow_mul]

theorem Control.compare {B : ShearHom r s} (hB : Control B U) [NeZero m]
    (v : Fin m → Vec r) (t : Fin m) {x y w z : Vec r}
    (hx : Nil.integral (x + v t - w)) (hy : Nil.integral (y + v t - z)) :
    ((shear r s).model 1).dist (B.atOne w) (B.atOne z) ≤
      U^26 * ((shear r s).model m).dist (packed B v x) (packed B v y) := by
  have h := (shear r s).dist_site_le m t (packed B v x) (packed B v y)
  rw [Nil.Model.dist_congr _ (site_equiv B v t hx) (site_equiv B v t hy)] at h
  exact (undo rfl hB.two hB.chart (hB.bound (v t)) _ _).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

#print axioms control
#print axioms Control.compare
end Cyclic.Orders.NearFour.Align
end
