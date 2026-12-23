import OrdersCoordQuantDefs

/-! Raw multiplication costs at most one term per intermediate index.
The number of indices is bounded by the number of padded monomials. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical
set_option autoImplicit false

namespace Tri.Quant
variable {ι : Type} [Fintype ι] (w : ι → ℕ)

lemma strict_norm (x : Vec (dim w)) (a b : ι) : ‖strict w x a b‖ ≤ ‖x‖ := by
  by_cases h : w a < w b
  · rw [strict_key w x h]
    exact norm_le_pi_norm _ _
  rw [strict_off w x h,norm_zero]
  exact norm_nonneg _

theorem join_unit [DecidableEq ι] (x y : Vec (dim w)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖join w x y‖ ≤ 2 + (Fintype.card ι : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  refine keys w ?_
  intro a b h
  rw [sub_eq_iff_eq_add.mp (join_correction w x y h),add_comm (2:ℝ)]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine (norm_sum_le _ _).trans ?_
    apply le_trans (b := ∑ _c : ι, (1:ℝ))
    · refine sum_le_sum fun c _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ ((strict_norm w x a c).trans hx) (norm_nonneg _)
        ((strict_norm w y c b).trans hy)
    simp
  · apply (norm_add_le _ _).trans
    exact (add_le_add ((norm_le_pi_norm x _).trans hx)
      ((norm_le_pi_norm y _).trans hy)).trans (by norm_num)

end Tri.Quant

namespace Bin
variable {d : ℕ}

theorem unitRaw_bounds (G : Model d) :
    let B := (2*((d:ℝ)+1))^(G.step*2+2)
    2 ≤ B ∧ (Tri.dim (grade G):ℝ) ≤ B ∧
      ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(unitRaw G).mul x y‖ ≤ B := by
  let b := 2*((d:ℝ)+1)
  have hb : 2 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1 : 1 ≤ b := by linarith
  have hidx : (Fintype.card (Index G):ℝ) ≤ b^G.step := by
    have he : (Fintype.card (Index G):ℝ) ≤ ((d:ℝ)+1)^G.step := by exact_mod_cast index_card G
    exact he.trans (pow_le_pow_left₀ (by positivity) (by dsimp [b]; linarith) _)
  have hdim : (Tri.dim (grade G):ℝ) ≤ (Fintype.card (Index G):ℝ)^2 := by
    exact_mod_cast Tri.dim_le (grade G)
  have hfac : 1 ≤ b^(G.step*2) := one_le_pow₀ h1
  have h2 : 4 ≤ b^2 := by nlinarith
  have hsize : 2 + b^(G.step*2) ≤ b^(G.step*2+2) := by
    rw [pow_add]
    nlinarith
  refine ⟨by change 2 ≤ b^(G.step*2+2); linarith, ?_, ?_⟩
  · refine hdim.trans ((pow_le_pow_left₀ (by positivity) hidx 2).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by omega)
  intro x y hx hy
  apply (Tri.Quant.join_unit (grade G) x y hx hy).trans
  exact le_trans (add_le_add le_rfl (hidx.trans (pow_le_pow_right₀ h1 (by omega)))) hsize

#print axioms unitRaw_bounds
end Bin
end Cyclic.Orders.Nil
