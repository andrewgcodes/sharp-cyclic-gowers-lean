import OrdersReturnExactFourAffine
import OrdersReturnExactFourParseval

/-! The one-axis covering estimate for both directions of the arithmetic
argument. All losses here are paid only in the number of test centers. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

namespace RowProof

lemma precision_bound {r A t : ℕ} (hA : 1 ≤ A) (ht : 2 ≤ t) (hr : r ≤ A*t^8) :
    8 * (((2^(t^9):ℕ):ℝ) * (eps (precision A t) + eps (precision A t)) +
      (r:ℝ)*eps (precision A t)) ≤ 1/2 := by
  have h₀ : A*t^8 ≤ A*t^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h₁ : (r:ℝ) ≤ 2^(A*t^9) := by
    exact_mod_cast ((hr.trans h₀).trans Nat.lt_two_pow_self.le)
  have h₂ : ((2^(t^9):ℕ):ℝ) ≤ 2^(A*t^9) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left (t^9) hA)
  have h₃ : (2:ℝ)^(A*t^9) * 2^6 ≤ 2^(precision A t) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hx : 0 < t^9 := by positivity
    rw [precision,add_mul]; omega
  unfold eps
  rw [← two_mul,← mul_assoc _ (2:ℝ) (1 / _),← add_mul,← mul_assoc,mul_one_div,div_le_div_iff₀
    (by positivity) (by norm_num)]
  linarith only [h₁,h₂,h₃]

end RowProof

open RowProof

theorem row_cover : RowCover := by
  intro A hA
  refine ⟨2*(loss A+1),by omega,?_⟩
  intro t ht p r _ I _ Y χ hY hχ E P f a v hp hb hf he
  obtain ⟨S,hS,hs,hf',hy⟩ := joint_cell ht Y hY E f hp hb hf
  have hv (i) : Flat Y S (eps (precision A t)) (v i) :=
    flat_coord (a := a i) (f := fun x => f x i) (fun x hx => he x (hS x hx) i)
      (fun x hx y hy => hf' x hx y hy i)
  have hc : HalvingCover (sums (2^(t^9)) (deltas (fun i => slopeMk χ (v i)) P))
      (slopeCell χ 2) (2*(loss A*t^17+1)) := by
    apply RowProof.covered S (loss A*t^17)
    intro u hu
    obtain ⟨z,hz,hflat⟩ := flat_sum v hv P _ _ hu
    exact ⟨z,hz,peak_of_close hs _ ((hflat.floor hy).close hχ (precision_bound hA ht hY.size))⟩
  obtain ⟨U,hU,h⟩ := hc
  refine ⟨U,hU.trans (Nat.pow_le_pow_right (by decide) ?_),h⟩
  rw [mul_assoc,add_mul,one_mul]
  have hpos : 0 < t^17 := by positivity
  omega

#print axioms row_cover
end Cyclic.Orders.NearFour.Exact
end
