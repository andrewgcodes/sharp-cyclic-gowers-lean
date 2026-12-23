import OrdersUnitsNearFourReadForms
import OrdersPeel

/-! Bounds after combining the signed whole-interval tests. Neither
the input multiplier nor the axis lengths enter the final budget. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope.WordRead
open Sharp (eps)
set_option autoImplicit false
variable {r m p n A B D : ℕ}

def radius (D m : ℕ) (X Y : ℝ) := D*X + m*(D*(2*X)+Y)
def exponent (A B : ℕ) := 4*(A+B+5)

lemma extend_lifts {u : ZMod p → Vec r} (h : Lifts A u) (h' : A ≤ B) : Lifts B u where
  size := h.size.trans h'
  bound x i := (h.bound x i).trans (pow_le_pow_right₀ (by norm_num) h')
  character := h.character
  regular := by
    intro _
    exact h.regular.trans (Nat.pow_le_pow_right (by decide) h')

lemma interval_scale (A : ℕ) (hn : 2 ≤ n) :
    32*(2:ℝ)^(A*n) ≤ 2^((A+5)*n) := by
  rw [show (32:ℝ) = 2^5 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by rw [add_mul]; omega)

lemma cost_bound (hn : 2 ≤ n) (hr : r ≤ 2^(A*n)) (hm : m ≤ 2^(A*n)) (hD : D ≤ 2^(B*n)) :
    radius D m ((2:ℝ)^(A*n)) ((2:ℝ)^(B*n)) + r * (2:ℝ)^((A+5)*n)
      ≤ (2:ℝ)^(exponent A B*n) := by
  let M := (2:ℝ)^((A+B+5)*n)
  have hM : 5 ≤ M := by
    apply le_trans (by norm_num : (5:ℝ) ≤ 2^3)
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hx : (2:ℝ)^(A*n) ≤ M := pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have hy : (2:ℝ)^(B*n) ≤ M := pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have hz : (2:ℝ)^((A+5)*n) ≤ M := pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have hr' : (r:ℝ) ≤ M := le_trans (by exact_mod_cast hr) hx
  have hm' : (m:ℝ) ≤ M := le_trans (by exact_mod_cast hm) hx
  have hd' : (D:ℝ) ≤ M := le_trans (by exact_mod_cast hD) hy
  have h₀ : 0 ≤ M := by positivity
  calc
    _ ≤ M*M + M*(M*(2*M)+M) + M*M := by unfold radius; gcongr
    _ = 2*M^3 + 3*M^2 := by ring
    _ ≤ 5*M^3 := by nlinarith [pow_le_pow_right₀ (show 1 ≤ M by linarith) (by decide : 2 ≤ 3)]
    _ ≤ M^4 := (mul_le_mul_of_nonneg_right hM (pow_nonneg h₀ 3)).trans_eq (pow_succ' M 3).symm
    _ = _ := by rw [exponent,mul_assoc,Nat.mul_comm 4,pow_mul]

lemma amount {M : ℕ} (hM : 1 ≤ M) (l : ℤ) (hl : l.natAbs ≤ M)
    {X : ℝ} (hX : 0 ≤ X) : (l.natAbs:ℝ)*(X/M) ≤ X := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← mul_div_assoc,div_le_iff₀ hm,mul_comm X]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hX

lemma sign_natAbs (l : ℤ) {V : Type} [AddCommGroup V] (x : V) :
    l.sign • (l.natAbs • x) = l • x := by
  rw [← natCast_zsmul,smul_smul,Int.sign_mul_natAbs]

lemma sign_le (l : ℤ) : (l.sign.natAbs:ℝ) ≤ 1 := by
  rcases Int.sign_trichotomy l with a | a | a <;> simp [a]

#print axioms cost_bound
#print axioms sign_natAbs
end Cyclic.Orders.NearFour.Slope.WordRead
end
