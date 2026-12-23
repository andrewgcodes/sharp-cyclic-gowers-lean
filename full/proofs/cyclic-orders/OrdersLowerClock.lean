import OrdersLowerUniform
import OrdersControlPeriod
import SharpCoordJoint

/-! Evaluation of a jet at a fixed time is multiplicative on the
zero-clock subgroup. The change to ordered coordinates need not be
linear. Its differential nevertheless gives the exact map on logs. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance Filter
open Sharp.Vertical (pairing)
open Sharp.Obstruction (exists_irrational approx_avoid_perturbed)
open Period (H tick tick_mul)
open scoped Classical Topology ContDiff
set_option autoImplicit false
variable {d p : ℕ} (J : Model d)

def atTime (t : ℝ) (x : Period.Jet J) := Period.atTime J x t

def LocalTest (F : (H J).Readout) : Prop :=
  ∀ a b, tick J b = 0 → atTime J (Int.fract (tick J a)) b = 0 →
    F ((H J).project ((H J).mul b a)) = F ((H J).project a)

def Ticking [NeZero p] (g : Cycle (H J) p) : Prop :=
  ∃ z : ℤ, tick J (g.path 1) = 1/(p:ℝ) + z

def JointFree {G : Model d} (u : ∀ p : ℕ, [NeZero p] → Cycle G p) : Prop :=
  ∀ l, Horizontal G l → ∀ c : ℤ, ∃ P : ℕ,
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ¬∃ z : ℤ, pairing l ((u p).path 1) + (c:ℝ)/p = z

theorem joint_free_cycles (G : Model d) : ∃ u, JointFree (G := G) u := by
  obtain ⟨x,hx⟩ := exists_irrational d
  refine ⟨fun p _ => approxCycle G x p,fun l hl c => ?_⟩
  have ht : Tendsto (fun p : ℕ => (p:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun p : ℕ => (c:ℝ)/p) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using ht.const_mul (c:ℝ)
  obtain ⟨P,hP⟩ := approx_avoid_perturbed (hx l hl.1) hc
  refine ⟨P,fun p _ _ hp => ?_⟩
  simp only [approxCycle,cycleTo_horizontal G p _ _ l hl]
  exact hP p hp

lemma tick_weight : (H J).w (Period.key J none) = 1 := Period.weight_key J none

lemma tick_coord (x : Period.Jet J) : tick J x = x (Period.key J none) := by
  have h := (Period.raw J).encode_diff (n := 1) (x := x) (y := 0)
    (fun i hi => ((Period.raw J).positive i |>.not_gt hi).elim)
    (Period.key J none) (tick_weight J).le
  simpa only [Raw.encode_zero,Pi.zero_apply,sub_zero] using! h

def tickLin := LinearMap.proj (R := ℝ) (φ := fun _ : Fin (Period.dim J) => ℝ) (Period.key J none)

lemma tickLin_apply (x : Period.Jet J) : tickLin J x = tick J x := (tick_coord J x).symm

lemma tick_exp (x : Period.Jet J) : tick J ((H J).exp x) = tick J x := by
  rw [tick_coord,tick_coord,exp_weight_one _ _ _ (tick_weight J)]

lemma tick_log (x : Period.Jet J) : tick J ((H J).log x) = tick J x := by
  rw [tick_coord,tick_coord,log_weight_one _ _ _ (tick_weight J)]

lemma atTime_mul (t : ℝ) (x y : Period.Jet J) (hy : tick J y = 0) :
    atTime J t ((H J).mul x y) = J.mul (atTime J t x) (atTime J t y) := by
  simp only [atTime,Period.atTime_mul,hy,add_zero]

lemma atTime_pow (t : ℝ) {x : Period.Jet J} (hx : tick J x = 0) (n : ℕ) :
    atTime J t ((H J).pow x n) = J.pow (atTime J t x) n := by
  induction n with
  | zero => exact Period.atTime_zero J t
  | succ n ih => rw [Model.pow_succ,atTime_mul J t _ x hx,ih,J.pow_succ]

def atTimeLin (t : ℝ) := (fderiv ℝ (atTime J t) 0).toLinearMap

theorem atTime_log (t : ℝ) {x : Period.Jet J} (hx : tick J x = 0) :
    J.log (atTime J t x) = atTimeLin J t ((H J).log x) := by
  let v := (H J).log x
  let f := fun u : ℝ => J.log (atTime J t ((H J).exp (u • v)))
  have hd : ContDiff ℝ ∞ (atTime J t) :=
    (Period.smooth_time J).comp (contDiff_id.prodMk contDiff_const)
  have hd' := (hd.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((H J).exp_ray_deriv v) (by simp)
  have hd'' : HasDerivAt f (atTimeLin J t v) 0 :=
    J.log_deriv.comp_hasDerivAt_of_eq 0 hd' (by simp [atTime])
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE _)
  have hz : f 0 = 0 := by simp [f,atTime]
  have he : Tendsto (fun n : ℕ => (n:ℝ) • f (n:ℝ)⁻¹) atTop (𝓝 (atTimeLin J t v)) := by
    simpa only [Function.comp_def,zero_add,hz,sub_zero, _root_.inv_inv] using
      hd''.tendsto_slope_zero.comp ht
  refine tendsto_nhds_unique (f := fun n : ℕ => (n:ℝ) • f (n:ℝ)⁻¹) ?_ he
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hv : tick J ((H J).exp ((n:ℝ)⁻¹ • v)) = 0 := by
    rw [tick_exp,← tickLin_apply,map_smul,tickLin_apply,tick_log,hx,smul_zero]
  simp only [f]
  rw [← J.log_pow,← atTime_pow J t hv,← Model.exp_nat,smul_inv_smul₀
    (Nat.cast_ne_zero.mpr hn.ne'),Model.exp_log]

#print axioms joint_free_cycles
#print axioms atTime_log
end Cyclic.Orders.Nil.Lower
end
