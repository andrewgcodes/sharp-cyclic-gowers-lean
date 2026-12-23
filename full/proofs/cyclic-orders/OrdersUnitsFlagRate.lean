import OrdersUnitsFlagDefs
import OrdersUnitsExactFourRound

/-! The bit spacing between the grid and the defining matrix pays
for the long directions. Only the rounding estimate uses the larger
budget. The operator estimate always uses the quadratic bit scale. -/
noncomputable section
namespace Cyclic.Orders.Flag.CutRate
set_option autoImplicit false
variable {k A S t d u : ℕ}

def budget (k A S : ℕ) := (A+2)*A + 2*A + k + 2 + S

lemma count (ht : 2 ≤ t) (hd : d ≤ A*t^k)
    (hu : t^k*u ≤ (A*t^2+2)*d) : u ≤ budget k A S*t^2 := by
  have hp : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^k by positivity)
  calc
    _ ≤ (A*t^2+2)*d := hu
    _ ≤ ((A+2)*t^2)*(A*t^k) := Nat.mul_le_mul (by rw [add_mul];omega) hd
    _ = t^k*(((A+2)*A)*t^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold budget;omega))

lemma size (ht : 2 ≤ t) (hd : d ≤ A*t^k) : (d:ℝ) ≤ (2:ℝ)^((A+k)*t^2) := by
  have h₁ : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : t ≤ t^2 := Nat.le_self_pow (by decide) t
  suffices h : d ≤ 2^((A+k)*t^2) by exact_mod_cast h
  refine hd.trans ?_
  rw [add_mul,pow_add,Nat.mul_comm k,pow_mul _ (t^2) k]
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=A)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ h₁)))
    (Nat.pow_le_pow_left (h₂.trans Nat.lt_two_pow_self.le) _)

lemma operator (ht : 2 ≤ t) (hd : d ≤ A*t^k) :
    1 + d * (2:ℝ)^(A*t^2) ≤ 2^(budget k A S*t^2) := by
  have hp : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
  let m := (A+k)*t^2 + A*t^2
  have he : (d:ℝ) * (2:ℝ)^(A*t^2) ≤ (2:ℝ)^m := by
    rw [show m = _ + _ from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (size ht hd) (by positivity)
  refine (add_le_add (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)) he).trans ?_
  rw [← mul_two,← pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  have h : (A+k+A)+1 ≤ budget k A S := by unfold budget; omega
  refine le_trans ?_ (Nat.mul_le_mul_right (t^2) h)
  rw [add_mul,one_mul,add_mul]
  exact Nat.add_le_add_left hp _

lemma rounding (hk : 2 ≤ k) (ht : 2 ≤ t) (hd : d ≤ A*t^k) :
    (d:ℝ) * ((2:ℝ)^(S*t^2) * 2^(t^k)) ≤ 2^(budget k A S*t^k) := by
  refine (mul_le_mul_of_nonneg_right (size ht hd) (by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hp : t^2 ≤ t^k := Nat.pow_le_pow_right (by omega) hk
  calc
    _ = (A+k+S)*t^2 + t^k := by ring
    _ ≤ (A+k+S)*t^k + t^k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _
    _ = (A+k+S+1)*t^k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold budget;omega)

#print axioms count
#print axioms operator
#print axioms rounding
end Cyclic.Orders.Flag.CutRate
end
