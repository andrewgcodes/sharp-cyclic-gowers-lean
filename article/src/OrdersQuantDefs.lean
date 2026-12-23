import OrdersCoordDecoder

/-! Coordinate size assumptions for the normalized transfer.
The radius is arbitrary. All powers used here are independent of
the dimension and height of the model. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

structure Model.ChartBound (M : ℝ) : Prop where
  one : 1 ≤ M
  mul : ∀ (R : ℝ), 1 ≤ R → ∀ (x y x' y' : Vec d),
    ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
      ‖G.mul x y - G.mul x' y'‖ ≤ M * R^G.step * max ‖x-x'‖ ‖y-y'‖
  inv : ∀ (R : ℝ), 1 ≤ R → ∀ (x y : Vec d), ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖G.inv x - G.inv y‖ ≤ M * R^G.step * ‖x-y‖

variable {G} {M L : ℝ}

theorem Model.ChartBound.mono (h : G.ChartBound M) (hc : M ≤ L) : G.ChartBound L := by
  refine ⟨h.one.trans hc,?_,?_⟩
  · intro R hR x y x' y' hx hy hx' hy'
    have := zero_le_one.trans hR
    exact (h.mul R hR x y x' y' hx hy hx' hy').trans (by gcongr)
  · intro R hR x y hx hy
    have := zero_le_one.trans hR
    exact (h.inv R hR x y hx hy).trans (by gcongr)

lemma Model.ChartBound.mul_bound (h : G.ChartBound M) (R : ℝ) (hr : 1 ≤ R)
    (x y : Vec d) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖G.mul x y‖ ≤ M*R^(G.step+1) := by
  have hp := zero_le_one.trans hr
  have h₀ : ‖(0 : Vec d)‖ ≤ R := by simpa using hp
  have ha := h.mul R hr x y 0 0 hx hy h₀ h₀
  rw [G.mul_zero,sub_zero,sub_zero,sub_zero] at ha
  rw [_root_.pow_succ,← mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (max_le hx hy)
    (mul_nonneg (zero_le_one.trans h.one) (pow_nonneg hp _)))

lemma Model.ChartBound.inv_bound (h : G.ChartBound M) (R : ℝ) (hr : 1 ≤ R)
    (x : Vec d) (hx : ‖x‖ ≤ R) : ‖G.inv x‖ ≤ M*R^(G.step+1) := by
  have hp := zero_le_one.trans hr
  have ha := h.inv R hr x 0 hx (by simpa using hp)
  rw [G.inv_zero,sub_zero,sub_zero] at ha
  rw [_root_.pow_succ,← mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (zero_le_one.trans h.one) (pow_nonneg hp _)))

end Cyclic.Orders.Nil
end
