import OrdersPromoteExactFourRates

/-! Summable allowances, including the transition between blocks. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve.Rates
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {m r J t : ℕ}

lemma room_step (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    updates r * shift m r + 1 + room m (r+1) ≤ room m r := by
  let a := 9*m+20-2*(r/16)
  have he := (exponent hm hr).1
  have h : updates r * shift m r + 1 ≤ 2^a := by
    rw [updates_eq,shift,chunk,show (64:ℕ) = 2^6 by rfl,← pow_add,← pow_add]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show
      9+r/16 + (6+(9*m-6-4*(r/16))) < a by unfold a;omega))
  unfold room
  rcases cases16 r with ⟨hp,hu⟩|⟨hp,hu,hv⟩
  · rw [hu,hp,add_mul,one_mul]
    exact (add_comm _ _).trans_le (Nat.add_le_add_left h _)
  have hh : 2^a = 2^(9*m+20-2*((r+1)/16))*4 := by
    rw [show a = 9*m+20-2*((r+1)/16)+2 by unfold a;omega,pow_add];rfl
  rw [hu,hv]
  change _ ≤ 17*2^a
  omega

lemma fee_le (hJ : 1 ≤ J / 2^r) :
    updates r * fee r (blocks r) (J/2^r) ≤ 2^52 * (J/2^(8*(r/16))) := by
  let p := r/16
  have he : 2^(6*p)*(J/2^r) ≤ J/2^(8*p) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(8*p))).mpr
    rw [Nat.mul_right_comm,← pow_add,Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (show 6*p+8*p ≤ r by unfold p;omega))).trans (Nat.div_mul_le_self _ _)
  rw [updates_eq,fee,blocks,depth]
  calc
    _ ≤ 2^(9+p) * (2^(p+1) * (2^(40+4*p)*(2*(J/2^r)))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = 2^(51+6*p)*(J/2^r) := by
      rw [show 51+6*p = (9+p)+((p+1)+((40+4*p)+1)) by omega]
      simp only [pow_add,pow_one];ring
    _ ≤ 2^52 * (J/2^(8*p)) := by
      rw [pow_add,Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide) he

lemma money_step (hJ : 1 ≤ J / 2^r) :
    updates r * fee r (blocks r) (J/2^r) + money J (r+1) ≤ money J r := by
  have h := fee_le hJ
  unfold money
  rcases cases16 r with ⟨hp,hu⟩|⟨hp,hu,hv⟩
  · rw [hp,hu,add_mul,one_mul]
    exact (add_comm _ _).trans_le (Nat.add_le_add_left h _)
  rw [hp,hu,hv,Nat.mul_add,Nat.mul_one,pow_add,← Nat.div_div_eq_div_mul]
  omega

lemma tests_le (r J : ℕ) : testBits r J ≤ updates r * fee r (blocks r) J := by
  unfold testBits fee
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by unfold blocks; positivity)))
    (Nat.le_mul_of_pos_left _ (by unfold updates; positivity))

lemma halt (hJ : J ≤ 2^(18*(m+1))) (r : ℕ) (hr : r < horizon J) :
    r ≤ 18*(m+1) := by
  have he := Nat.log_mono_right (b := 2) hJ
  rw [Nat.log_pow (by decide : 1 < 2)] at he
  unfold horizon at hr
  omega

lemma room_initial (m : ℕ) {H : ℕ} (hH : H ≤ 2^(9*m+9)) :
    room m 0 + H + 1 ≤ expCap m := by
  have h₀ : units 0 = 32 := rfl
  have hp : 1 ≤ 2^(9*m) := Nat.one_le_two_pow
  rw [room,h₀,show (0:ℕ)/16=0 by rfl,mul_zero,tsub_zero,expCap,pow_add,pow_add]
  rw [pow_add] at hH
  omega

lemma scale_initial (hm : 20 ≤ m) {H : ℕ} (hH : 2^(9*m) ≤ H) : scale m 0 ≤ 2^H := by
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ hH
  rw [show units 0 = 32 by rfl,chunk,show (0:ℕ)/16=0 by rfl,mul_zero,tsub_zero,
    show (32:ℕ) = 2^5 by rfl,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def plan (hm : 20 ≤ m) (hj : 1 ≤ J) (hJ : J ≤ 2^(18*(m+1)))
    {H : ℕ} (lo : 2^(9*m) ≤ H) (hi : H ≤ 2^(9*m+9)) :
    Schedule J (horizon J) H (expCap m) (2^57*J) where
  scale := scale m
  room := room m
  money := money J
  start := scale_initial hm lo
  finish := Nat.one_le_two_pow
  stop := Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) J)
  room_start := room_initial _ hi
  money_start := by
    simp only [money,show units 0 = 32 by rfl,show (0:ℕ)/16=0 by rfl,mul_zero,pow_zero,Nat.div_one,
      ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  next := by
    intro r hr
    have hh := halt hJ _ hr
    have hp : 1 ≤ J / 2^r := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^r)).mpr
      rw [one_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show r ≤ Nat.log 2 J from Nat.le_of_lt_succ hr)).trans (Nat.pow_log_le_self _ (Nat.ne_of_gt hj))
    exact ⟨chunk m r,blocks r,shift m r,build hm hh hp ((Nat.div_le_self _ _).trans hJ),
      room_step hm hh,money_step hp,tests_le _ _⟩

#print axioms plan
end Cyclic.Orders.NearFour.Exact.Halve.Rates
end
