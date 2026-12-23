import OrdersControlQuantBounds

/-! Uniform estimates for the binomial group law on the unit box.
Each coefficient is a difference at zero of order at most k, hence
the only evaluations needed are at distance at most k+1. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period.Quant
set_option autoImplicit false
variable {d k B n : ℕ} {G : Model d} {M C U : ℝ}

lemma unit_value (h : CurveBound G.step C) {x : Jet G} (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : ‖t‖ ≤ G.step+1) : ‖value G x t‖ ≤ C :=
  (value_norm h x hx ht).trans (mul_le_of_le_one_right (by linarith [h.two]) hx)

lemma unit_time (h : CurveBound G.step C) (hg : G.ChartBound M)
    {x y : Jet G} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hn : n ≤ G.step) :
    ‖G.mul (value G x (n+clock G y)) (value G y n)‖ ≤ M*C^(G.step+1) := by
  have hn' : ‖(n:ℝ)‖ ≤ G.step := by simpa using (Nat.cast_le.mpr hn : (n:ℝ) ≤ G.step)
  refine hg.mul_bound C (by linarith [h.two]) _ _ (unit_value h hx ?_) (unit_value h hy ?_)
  · exact (norm_add_le _ _).trans (add_le_add hn' ((clock_norm _ _).trans hy))
  exact hn'.trans (le_add_of_nonneg_right zero_le_one)

theorem unit_join (h : CurveBound G.step C) (hg : G.ChartBound M)
    {x y : Jet G} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(raw G).mul x y‖ ≤ 2^G.step*(M*C^(G.step+1)) := by
  have hC : 1 ≤ C := by linarith [h.two]
  have hM := hg.one
  have hle : 2 ≤ 2^G.step*(M*C^(G.step+1)) := by
    refine le_trans h.two ?_
    exact (le_self_pow₀ hC (Nat.succ_ne_zero _)).trans
      ((le_mul_of_one_le_left (by positivity) hM).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
  have hnn : 0 ≤ 2^G.step*(M*C^(G.step+1)) := by positivity
  refine (pi_norm_le_iff_of_nonneg hnn).mpr ?_
  apply keys
  · change ‖clock G (join G x y)‖ ≤ _
    rw [clock_join]
    exact (norm_add_le _ _).trans ((add_le_add ((clock_norm _ _).trans hx)
      ((clock_norm _ _).trans hy)).trans (by linarith))
  intro i j
  have hj : j.val ≤ G.step := j.isLt.le.trans (G.degree i)
  change ‖terms G (join G x y) i j‖ ≤ _
  rw [join,terms_pack]
  refine (coeff_bound _ _ (M := M*C^(G.step+1)) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity))
  exact fun l hl => (norm_le_pi_norm _ i).trans (unit_time h hg hx hy (hl.trans hj))

lemma raw_growth (h : CurveBound G.step C) (hC : C ≤ U)
    (hu : 2 ≤ U) (hg : G.ChartBound U) {x y : Jet G} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(raw G).mul x y‖ ≤ U^(G.step+(1+(G.step+1))) := by
  have h₀ : 0 ≤ C := by linarith [h.two]
  refine (unit_join h hg hx hy).trans ?_
  rw [pow_add U G.step,pow_add U 1,pow_one]
  gcongr

#print axioms unit_join
#print axioms raw_growth
end Cyclic.Orders.Nil.Period.Quant
