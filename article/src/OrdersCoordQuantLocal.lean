import OrdersQuantDefs

/-! Quantitative local displacement and a uniform injectivity radius.
The first nonzero layer of a lattice element survives conjugation unchanged. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {M C : ℝ}

theorem ChartBound.stepBound (h : G.ChartBound M) : G.StepBound (M^(G.step+2)) := by
  have hp := zero_le_one.trans h.one
  refine ⟨one_le_pow₀ h.one, ?_, ?_⟩
  · intro b x hb hx
    have ha := h.mul 1 le_rfl b x 0 x hb hx (by simp) hx
    simp only [zero_mul,sub_zero,sub_self,norm_zero,max_eq_left (norm_nonneg _),one_pow,
      mul_one] at ha
    apply ha.trans
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by omega)) (norm_nonneg _)
  · intro b x hb hx
    have hi := h.inv 1 le_rfl b 0 hb (by simp)
    simp only [inv_zero,sub_zero,one_pow,mul_one] at hi
    have ha := h.mul M h.one (G.inv b) x 0 x (hi.trans (mul_le_of_le_one_right hp hb))
      (hx.trans h.one) (by simpa using hp) (hx.trans h.one)
    simp only [zero_mul,sub_zero,sub_self,norm_zero,max_eq_left (norm_nonneg _)] at ha
    refine ha.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)
    rw [_root_.pow_add]
    ring

theorem small_stabilizer {x b : Vec d} (h : G.EquivMod x (G.mul b x)) (hb : ‖b‖ < 1) :
    b = 0 := by
  obtain ⟨a,ha,he⟩ := equiv_iff.mp h
  have hl (n : ℕ) : G.level n b ∧ G.level n a := by
    induction n with
    | zero => exact ⟨fun _ hi => by omega,fun _ hi => by omega⟩
    | succ n ih =>
      have hh (i : Fin d) (hi : G.w i < n+1) : b i = 0 ∧ a i = 0 := by
        have h' := congrFun he i
        rw [G.mul_low (G.level_one x) ih.2 i (by omega),
          G.mul_low ih.1 (G.level_one x) i hi] at h'
        have hei : b i = a i := by linarith
        obtain ⟨z,hz⟩ := ha i
        have hsmall : |b i| < 1 := (abs_coord_le b i).trans_lt hb
        rw [hei,hz,abs_lt] at hsmall
        have h₁ : (-1:ℤ) < z := by exact_mod_cast hsmall.1
        have h₂ : z < 1 := by exact_mod_cast hsmall.2
        simp [hei,hz,show z = 0 by omega]
      exact ⟨fun i hi => (hh i hi).1,fun i hi => (hh i hi).2⟩
  exact G.level_end (hl _).1

theorem StepBound.unique (h : G.StepBound C) {b c x y : Vec d}
    (hb : G.EquivMod (G.mul b x) y) (hc : G.EquivMod (G.mul c x) y)
    (hb' : 4*C*‖b‖ ≤ 1) (hc' : 4*C*‖c‖ ≤ 1) : b = c := by
  have hb₁ := le_mul_of_one_le_left (norm_nonneg b) h.one
  have hc₁ := le_mul_of_one_le_left (norm_nonneg c) h.one
  have he := (hb.trans hc.symm).mul_left (G.inv b)
  rw [G.inv_mul_cancel,← G.assoc] at he
  have he' : G.mul (G.inv b) c = 0 := by
    apply small_stabilizer he
    apply (norm_le_norm_sub_add _ c).trans_lt
    have hback := h.backward b c (by linarith) (by linarith)
    linarith
  rw [← G.mul_zero b,← he',G.mul_inv_cancel]

theorem ChartBound.unique (h : G.ChartBound M) {b c x y : Vec d}
    (hb : G.EquivMod (G.mul b x) y) (hc : G.EquivMod (G.mul c x) y)
    (hb' : 4*M^(G.step+2)*‖b‖ ≤ 1) (hc' : 4*M^(G.step+2)*‖c‖ ≤ 1) : b = c :=
  h.stepBound.unique hb hc hb' hc'

#print axioms ChartBound.stepBound
#print axioms ChartBound.unique
end Cyclic.Orders.Nil.Model
