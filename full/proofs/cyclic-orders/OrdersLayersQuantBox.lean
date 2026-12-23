import OrdersLayersQuantLine

/-! Bounds on affine lines give a dimension-free bound for maps on
the unit ball, extrapolation to every larger ball, and a Lipschitz
estimate there. The product norm is the max norm. -/
noncomputable section
namespace Cyclic.Orders.Nil.LineBound
set_option autoImplicit false
variable {k d : ℕ} {A R : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Vec d}

def Poly (k : ℕ) (f : E → Vec d) : Prop :=
  ∀ x v : E, ∀ i, realCurve.deg k (fun t : ℝ => f (x + t • v) i)

def Ball (f : E → Vec d) (A : ℝ) : Prop := ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ A

def lipCost (k : ℕ) : ℝ := cost k * cost k * 3^k

lemma lipCost_one (k : ℕ) : 1 ≤ lipCost k :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (cost_one k) (cost_one k))
    (one_le_pow₀ (by norm_num))

theorem Poly.grow (hf : Poly k f) (hA : 0 ≤ A) (hb : Ball f A)
    (hr : 1 ≤ R) (x : E) (hx : ‖x‖ ≤ R) : ‖f x‖ ≤ cost k * A * R^k := by
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hc := zero_le_one.trans (cost_one k)
  let v := R⁻¹ • x
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = R⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr'.le)]
    exact (inv_mul_le_iff₀ hr').mpr (by simpa using hx)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |f (0 + t • v) i| ≤ A := by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ _).trans (hb _ ?_)
    rw [zero_add,norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_one₀ ht' (norm_nonneg _) hv
  have h := growth (hf 0 v i) hA hi hr
  simpa only [zero_add,v,smul_inv_smul₀ hr'.ne',Real.norm_eq_abs] using h

theorem Poly.lip (hf : Poly k f) (hA : 0 ≤ A) (hb : Ball f A)
    (hr : 1 ≤ R) (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖f x - f y‖ ≤ lipCost k * A * R^k * ‖x-y‖ := by
  by_cases he : x = y
  · simp [he]
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hc := zero_le_one.trans (cost_one k)
  let u := ‖x-y‖ / (2*R)
  have hu : 0 < u := div_pos (norm_sub_pos_iff.mpr he) (by positivity)
  have hu' : u ≤ 1 := (div_le_one (by positivity : 0 < 2*R)).mpr
    ((norm_sub_le _ _).trans (by linarith))
  have hu'' : u ≤ ‖x-y‖ := div_le_self (norm_nonneg _) (by linarith)
  let v := u⁻¹ • (x-y)
  have hv : ‖v‖ ≤ 2*R := by
    rw [show v = u⁻¹ • (x-y) from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
    exact (inv_mul_le_iff₀ hu).mpr (le_of_eq (div_mul_cancel₀ _ (by positivity : 2*R ≠ 0)).symm)
  have hu₁ : y + u • v = x := by rw [show v = u⁻¹ • (x-y) from rfl,
    smul_inv_smul₀ hu.ne',add_sub_cancel]
  refine (pi_norm_le_iff_of_nonneg (by unfold lipCost; positivity)).mpr fun i => ?_
  let M := cost k * A * (3*R)^k
  have hM : 0 ≤ M := by unfold M; positivity
  have hi (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |f (y + t • v) i| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ _).trans (hf.grow hA hb (by linarith : 1 ≤ 3*R) _ ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg ht]
    have htv := (mul_le_of_le_one_left (norm_nonneg v) ht').trans hv
    linarith
  have h := change (hf y v i) hM hi hu.le hu'
  rw [hu₁,zero_smul,add_zero] at h
  rw [Pi.sub_apply,Real.norm_eq_abs]
  refine (h.trans (mul_le_mul_of_nonneg_left hu'' (mul_nonneg hc hM))).trans_eq ?_
  unfold M lipCost
  rw [mul_pow]
  ring

#print axioms Poly.grow
#print axioms Poly.lip
end Cyclic.Orders.Nil.LineBound
end
