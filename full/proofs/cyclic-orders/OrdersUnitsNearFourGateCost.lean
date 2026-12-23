import OrdersUnitsNearFourGateDefs

noncomputable section
namespace Cyclic.Orders.NearFour.Gate
set_option autoImplicit false

lemma cost_envelope (r s : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    R + ((r:ℝ)+1)*((r:ℝ)+1)*(2*R*R) + s*R ≤ cost r s R := by
  let A := (r:ℝ)+s+1
  let X := A*(R+1)
  have hr : (r:ℝ)+1 ≤ A := by unfold A; linarith
  have hs : (s:ℝ) ≤ A := by unfold A; linarith
  have ha : 1 ≤ A := by linarith
  have h₁ : R ≤ X := by
    apply le_trans (show R ≤ R+1 by linarith)
    exact le_mul_of_one_le_left (by linarith) ha
  have h₂ : ((r:ℝ)+1)*R ≤ X := by unfold X; gcongr;linarith
  have h₃ : (s:ℝ)*R ≤ X := by unfold X; gcongr;linarith
  have h₄ : 1 ≤ X := hR.trans h₁
  have hz : 0 ≤ R := zero_le_one.trans hR
  calc
    _ = R + 2*(((r:ℝ)+1)*R)^2 + s*R := by ring
    _ ≤ X + 2*X^2 + X := by gcongr
    _ ≤ 4*X^2 := by nlinarith
    _ ≤ (10*X)^4 := by
      have hh := pow_le_pow_right₀ h₄ (by decide : 2 ≤ 4)
      rw [mul_pow]
      nlinarith
    _ = cost r s R := by rw [cost,mul_assoc]

lemma le_cost (r s : ℕ) {R : ℝ} (hR : 1 ≤ R) : R ≤ cost r s R :=
  by
    have := zero_le_one.trans hR
    refine le_trans ?_ (cost_envelope r s hR)
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma one_le_cost (r s : ℕ) {R : ℝ} (hR : 1 ≤ R) : 1 ≤ cost r s R := hR.trans (le_cost r s hR)

lemma cost_le {r s n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hr : r ≤ 2^n) (hs : s ≤ 2^n)
    (hR : 1 ≤ R) (hb : R ≤ (2:ℝ)^n) : cost r s R ≤ (2:ℝ)^(24*n) := by
  let M := (2:ℝ)^n
  have hM : 4 ≤ M := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  have hr' : (r:ℝ) ≤ M := by unfold M; exact_mod_cast hr
  have hs' : (s:ℝ) ≤ M := by unfold M; exact_mod_cast hs
  have hb' : R ≤ M := hb
  have ha : 10 ≤ M^2 := by nlinarith
  have hh : (r:ℝ)+s+1 ≤ M^2 := by nlinarith
  have hh' : R+1 ≤ M^2 := by nlinarith
  calc
    _ ≤ (M^2*M^2*M^2)^4 := by unfold cost; gcongr
    _ = M^24 := by ring
    _ = _ := by rw [Nat.mul_comm 24, pow_mul]

#print axioms cost_le
end Cyclic.Orders.NearFour.Gate
end
