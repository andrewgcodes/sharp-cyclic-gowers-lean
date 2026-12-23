import OrdersCoordQuantLocal
import OrdersCoordQuantDilation

/-! Small displacements on consecutive images are determined by
one another. Each application of the dilation expands every
nonzero coordinate by a factor of at least two. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d e : ℕ} {M K D : ℝ} {G : Model d} {J : Model e}

structure Expands (δ : J.Hom J) (D : ℝ) : Prop where
  one : 1 ≤ D
  lower : ∀ x, 2*‖x‖ ≤ ‖δ.toFun x‖
  upper : ∀ x, ‖δ.toFun x‖ ≤ D*‖x‖

theorem Bin.expands (G : Model d) : Expands (Bin.dilation G) ((2:ℝ)^G.step) := by
  let H := (Bin.representation G).model
  refine ⟨one_le_pow₀ (by norm_num),?_,?_⟩
  · intro x
    rw [← Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← norm_smul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply le_trans _ (norm_le_pi_norm ((Bin.dilation G).toFun x) i)
    rw [Bin.dilation_apply,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (Nat.ne_of_gt (H.positive i))) (norm_nonneg _)
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Bin.dilation_apply,norm_mul,norm_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (H.degree i))
      (norm_le_pi_norm x i) (norm_nonneg _) (by positivity)

theorem Expands.telescope {δ : J.Hom J} (h : Expands δ D) (hK : J.StepBound K)
    {r : ℝ} (hr : 0 ≤ r) (hs : 4*K*K*D*r < 1)
    (x y : Vec e) (n : ℕ)
    (hh : ∀ j : ℕ, j ≤ n → J.dist ((δ.toFun^[j]) x) ((δ.toFun^[j]) y) ≤ r) :
    ∃ b, J.EquivMod (J.mul b x) y ∧ 2^n*‖b‖ ≤ K*r := by
  have hd := h.one
  have hk := hK.one
  have hkr : K*r < 1 := by
    apply lt_of_le_of_lt _ hs
    have h₁ : 1 ≤ 4*K*D := one_le_mul_of_one_le_of_one_le (by linarith) hd
    simpa only [one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hK.pos.le hr)
  have dis (j : ℕ) (hj : j ≤ n) : ∃ b,
      J.EquivMod (J.mul b ((δ.toFun^[j]) x)) ((δ.toFun^[j]) y) ∧ ‖b‖ ≤ K*r := by
    have hc := mul_le_mul_of_nonneg_left (hh j hj) hK.pos.le
    obtain ⟨b,hb,hb'⟩ := hK.displacement (hc.trans_lt hkr)
    exact ⟨b,hb,hb'.trans hc⟩
  choose b hb hb' using dis
  have aux (j : ℕ) (hj : j ≤ n) : 2^j*‖b 0 (Nat.zero_le n)‖ ≤ ‖b j hj‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ n := by omega
      have he := δ.equiv (hb j hj')
      rw [δ.mul,← Function.iterate_succ_apply' δ.toFun j x,← Function.iterate_succ_apply' δ.toFun j y] at he
      have hsmall {z : Vec e} (hz : ‖z‖ ≤ D*(K*r)) : 4*K*‖z‖ ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left hz (by linarith)) ?_
        linarith only [hs]
      have eq := hK.unique he (hb (j+1) hj)
        (hsmall ((h.upper _).trans (mul_le_mul_of_nonneg_left (hb' j hj') (by linarith))))
        (hsmall ((hb' _ hj).trans (le_mul_of_one_le_left (by positivity) hd)))
      rw [← eq,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih hj') (by norm_num)).trans (h.lower _)
  exact ⟨b 0 (Nat.zero_le n),hb 0 _,(aux n le_rfl).trans (hb' _ le_rfl)⟩

#print axioms Expands.telescope
end Cyclic.Orders.Nil
end
