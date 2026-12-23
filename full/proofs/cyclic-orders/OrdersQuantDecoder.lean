import OrdersQuantExpand

/-! Scale selection for real Lipschitz constants. Far pairs use
the unit bound. For near pairs the last dilation controls the
displacement of the original pair before applying the retraction. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d e u n : ℕ} {M L K D : ℝ} {G : Model d} {J : Model e} {U : Model u}

theorem Expands.estimate {δ : J.Hom J} (h : Expands δ D) (hK : J.StepBound K)
    (π : G.Hom J) (hL : 1 ≤ L)
    (hinv : ∀ x y b, ‖b‖ ≤ L⁻¹ →
      J.EquivMod (J.mul b (π.toFun x)) (π.toFun y) → G.dist x y ≤ L*‖b‖)
    (hM : 1 ≤ M) (hcost : M * L * K ≤ 2^n)
    (ψ : G.Hom U) (hp : ∀ x y, ∀ j : ℕ, j ≤ n →
      J.dist ((δ.toFun^[j]) (π.toFun x)) ((δ.toFun^[j]) (π.toFun y)) ≤
        U.dist (ψ.toFun x) (ψ.toFun y))
    {f : Vec d → ℂ} (hf : G.Decoder 1 M f) (x y : Vec d) :
    ‖f x - f y‖ ≤ 8*K*K*D*U.dist (ψ.toFun x) (ψ.toFun y) := by
  let r := U.dist (ψ.toFun x) (ψ.toFun y)
  have hr : 0 ≤ r := U.dist_nonneg _ _
  have hk := hK.one
  have hd := h.one
  have hkr : 1 ≤ 4*K*K*D :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hk) hd
  by_cases hδ : 4*K*K*D*r < 1
  · obtain ⟨b,hb,hb'⟩ := h.telescope hK hr hδ _ _ n (hp x y)
    have hm : M*(L*‖b‖) ≤ r := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
      calc
        _ = M*L*(2^n*‖b‖) := by ring
        _ ≤ M*L*(K*r) := by gcongr
        _ = M*L*K*r := by ring
        _ ≤ _ := by gcongr
    have hlo : ‖b‖ ≤ L⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (by linarith : 0 < L)).mpr
      have hr' := (le_mul_of_one_le_left hr hkr).trans hδ.le
      rw [mul_comm]
      exact (le_mul_of_one_le_left (by positivity) hM).trans (hm.trans hr')
    calc
      _ ≤ M*G.dist x y := hf.2 _ _
      _ ≤ M*(L*‖b‖) := mul_le_mul_of_nonneg_left (hinv _ _ b hlo hb) (by linarith)
      _ ≤ r := hm
      _ ≤ 8*K*K*D*r := le_mul_of_one_le_left hr (by linarith only [hkr])
  · apply (norm_sub_le _ _).trans
    change _ ≤ 8*K*K*D*r
    linarith only [hf.1 x,hf.1 y,hδ]

#print axioms Expands.estimate
end Cyclic.Orders.Nil
end
