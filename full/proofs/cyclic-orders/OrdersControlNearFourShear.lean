import OrdersControlNearFour
import OrdersApexNearFourRate

/-! A uniform clock for any shear family with at most R horizontal
letters, R affine gates, and R samples. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

theorem shear_pull_uniform :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {R r s m : ℕ} [NeZero m] {B : ℝ},
      r ≤ R → s ≤ R → m ≤ R → 2 ≤ B → (R:ℝ) ≤ B →
        ∃ D ≤ 720*R^2, ∃ J : Model D,
          J.step = 3 ∧ J.Rationality 1 ∧ J.PresentationHeight 1 ∧
          UniformBlock ((shear r s).model m) J B (B^C) := by
  obtain ⟨C,hC,h⟩ := pattern_pull_uniform
  refine ⟨8*C,Nat.mul_pos (by decide) hC,?_⟩
  intro R r s m _ B hr hs hm hB hR
  have hsize := shear_size ((NeZero.pos m).trans_le hm) hr hs hm
  have hh : B ≤ B^8 := le_self_pow₀ (by linarith) (by decide)
  have hbound (x : ℕ) (hx : x ≤ 45*R^2) : (x:ℝ) ≤ B^8 := by
    have he : 45 ≤ B^6 := le_trans (by norm_num : (45:ℝ) ≤ 2^6)
      (pow_le_pow_left₀ (by norm_num) hB _)
    rw [show B^8 = B^6 * B^2 from pow_add B 6 2]
    exact (show (x:ℝ) ≤ 45*(R:ℝ)^2 by exact_mod_cast hx).trans
      (mul_le_mul he (pow_le_pow_left₀ (by positivity) hR _) (by positivity) (by linarith))
  obtain ⟨D,hD,J,hJ,h₁,h₂,h₃⟩ := h (shear r s) m ⟨Letter.base,by change 0 < 3;decide⟩
    (hB.trans hh) (hbound _ (by omega)) (hbound _ (by omega))
  refine ⟨D,hD.trans hsize,J,hJ,h₁,h₂,?_⟩
  rw [pow_mul]
  intro N p _ _ u hu t q
  obtain ⟨g,hg,hl,hread⟩ := h₃ hu t q
  exact ⟨g,hg,hl,fun {_} hF => hread (Period.Quant.weaken hF hh)⟩

#print axioms shear_pull_uniform
end Cyclic.Orders.NearFour
end
