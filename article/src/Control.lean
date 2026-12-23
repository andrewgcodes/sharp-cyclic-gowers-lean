import ControlError

/-!
# Quantitative control from presentation height

For any ordered degree-three coordinate model, unit commutator height M
implies cubic growth and quadratic local Lipschitz bounds for both operations
with common constant (1 + d + M)^24.
-/
noncomputable section
namespace Cyclic.Control
open Coord
set_option autoImplicit false
variable {d : ℕ} {D R δ : ℝ} {G : Model d} {x y x' y' : Vec d}

private lemma absorb (hD : 2 ≤ D) (hR : 1 ≤ R) (hδ : 0 ≤ δ) :
    δ + D^22 * R^2 * δ ≤ D^23 * R^2 * δ := by
  have h₁ : 1 ≤ D ^ 22 := one_le_pow₀ (by linarith)
  have h₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have h : δ ≤ D^22 * R^2 * δ := le_mul_of_one_le_left hδ (one_le_mul_of_one_le_of_one_le h₁ h₂)
  calc
    _ ≤ 2 * D^22 * R^2 * δ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (bump hD 22) (sq_nonneg R)) hδ

namespace Bound
variable (B : Bound G D)
include B

lemma mul_diff (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hx' : ‖x'‖ ≤ R) (hy' : ‖y'‖ ≤ R) :
    ‖G.mul x y - G.mul x' y'‖ ≤ D^23 * R^2 * (‖x - x'‖ + ‖y - y'‖) := by
  have hc := B.err_diff hR hx hy hx' hy'
    (le_add_of_nonneg_right (norm_nonneg (y - y')))
    (le_add_of_nonneg_left (norm_nonneg (x - x')))
  have he : G.mul x y - G.mul x' y' =
      ((x - x') + (y - y')) + (err G x y - err G x' y') := by
    unfold err
    abel
  rw [he]
  exact (norm_add_le_of_le (norm_add_le _ _) hc).trans (absorb B.two hR (by positivity))

lemma inv_diff (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) :
    ‖G.inv x - G.inv x'‖ ≤ D^23 * R^2 * ‖x - x'‖ := by
  have hn : ‖-x - -x'‖ ≤ ‖x - x'‖ := by rw [neg_sub_neg, norm_sub_rev x' x]
  have hc := B.err_diff hR hx ((norm_neg x).le.trans hx) hx' ((norm_neg x').le.trans hx')
    le_rfl hn
  rw [inv_eq G x,inv_eq G x',sub_sub_sub_comm]
  exact (norm_sub_le_of_le hn hc).trans (absorb B.two hR (norm_nonneg _))

lemma laws : G.Control (D^24) := by
  have hd := B.nonneg
  have hp := pow_le_pow_right₀ B.one (by decide : 23 ≤ 24)
  refine ⟨one_le_pow₀ B.one,?_,?_,?_,?_⟩
  · intro R hR x y hx hy
    have h0 : ‖(0 : Vec d)‖ ≤ R := norm_zero.le.trans (zero_le_one.trans hR)
    have h := B.mul_diff hR hx hy h0 h0
    simp only [Model.zero_mul,sub_zero] at h
    calc
      _ ≤ D^23 * R^2 * (‖x‖ + ‖y‖) := h
      _ ≤ D^23 * R^2 * (R + R) := mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)
      _ = 2 * D^23 * R^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bump B.two 23) (by positivity)
  · intro R hR x hx
    have h0 : ‖(0 : Vec d)‖ ≤ R := norm_zero.le.trans (zero_le_one.trans hR)
    have h := B.inv_diff hR hx h0
    simp only [Model.inv_zero,sub_zero] at h
    calc
      _ ≤ D^23 * R^2 * ‖x‖ := h
      _ ≤ D^23 * R^2 * R := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = D^23 * R^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  · intro R hR x y x' y' hx hy hx' hy'
    exact (B.mul_diff hR hx hy hx' hy').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg R)) (by positivity))
  · intro R hR x x' hx hx'
    exact (B.inv_diff hR hx hx').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg R)) (norm_nonneg _))

end Bound

theorem control_explicit (d : ℕ) (G : Model d) (M : ℕ) (hM : 1 ≤ M)
    (h : G.PresentationHeight M) : G.Control ((1+d+(M : ℝ))^24) :=
  (bound_of_height hM h).laws

theorem control : ∃ c : ℕ, ∀ (d : ℕ) (G : Model d) (M : ℕ),
    1 ≤ M → G.PresentationHeight M → G.Control ((1+d+(M : ℝ))^c) :=
  ⟨24,control_explicit⟩

#print axioms Bound.mul_diff
#print axioms Bound.inv_diff
#print axioms Bound.laws
#print axioms control_explicit
#print axioms control
end Cyclic.Control
