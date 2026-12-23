import OrdersPromoteExactFourSchedule

/-! Integer scales for successive stages. Sixteen halvings form
one block. At a block boundary the sample count doubles and the
available binary digit length drops by a factor of sixteen. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve.Rates
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {m r J : ℕ}

def units (r : ℕ) := 32 - r%16
def chunk (m r : ℕ) := 2^(9*m - 6 - 4*(r/16))
def scale (m r : ℕ) := 2^(units r * chunk m r)
def blocks (r : ℕ) := 2^(40+4*(r/16))
def expCap (m : ℕ) := 2^(9*m+32)
def shift (m r : ℕ) := 64 * chunk m r
def room (m r : ℕ) := units r * 2^(9*m + 20 - 2*(r/16))
def money (J r : ℕ) := units r * (2^52 * (J/2^(8*(r/16))))
def horizon (J : ℕ) := Nat.log 2 J + 1

lemma cases16 (r : ℕ) :
    ((r+1)/16 = r/16 ∧ units r = units (r+1)+1) ∨
    ((r+1)/16 = r/16+1 ∧ units r = 17 ∧ units (r+1) = 32) := by
  unfold units;omega

lemma unit_bound (r : ℕ) : 17 ≤ units r ∧ units r ≤ 32 := by unfold units;omega

lemma exponent (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    9*m - 6 - 4*(r/16) ≥ 3*m ∧ 9*m - 6 - 4*((r+1)/16) ≥ 3*m := by omega

lemma chunk_large (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) : 128*(m+1) ≤ chunk m r := by
  have he := (exponent hm hr).1
  calc
    _ ≤ 2^7*2^m := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := m))
    _ ≤ chunk m r := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

lemma chunk_step (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    chunk m r + units (r+1)*chunk m (r+1) ≤ units r*chunk m r := by
  rcases cases16 r with ⟨hp,hu⟩|⟨hp,hu,hv⟩
  · rw [hu,show chunk m (r+1) = chunk m r by unfold chunk;rw [hp],add_mul,one_mul,add_comm]
  have ht := (exponent hm hr).2
  have he : chunk m r = chunk m (r+1) * 16 := by
    unfold chunk
    rw [show 9*m-6-4*(r/16) = 9*m-6-4*((r+1)/16)+4 by omega,pow_add];rfl
  rw [hu,hv,he];omega

lemma chunk_next (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    scale m (r+1) ≤ 2^(32*chunk m r) := by
  have h := chunk_step hm hr
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (le_trans (Nat.le_add_left _ _) h) (Nat.mul_le_mul_right _ (unit_bound _).2)

lemma updates_eq (r : ℕ) : updates r = 2^(9+r/16) := by rw [updates,pow_add];rfl

lemma scale_gap (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    2^(updates r) * scale m (r+1) ≤ scale m r := by
  have h := (exponent hm hr).1
  have hu : updates r ≤ chunk m r := by
    rw [updates_eq];exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold scale
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add_right hu _).trans (chunk_step hm hr))

lemma block_length (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    expCap m < chunk m r * blocks r := by
  have h := (exponent hm hr).1
  unfold expCap chunk blocks
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma width_base (l b d q : ℕ) (hd : 1 ≤ d) :
    4*(2*l*b + l*(d*(2*q+1)*b)) ≤ 2^4*l*d*(q+1)*b := by
  calc
    _ ≤ 4*(2*l*d*b + l*(d*(2*q+1)*b)) := by
      have hh : 2*l ≤ 2*l*d := Nat.le_mul_of_pos_right _ hd
      gcongr
    _ = (4*(2+(2*q+1)))*(l*d*b) := by ring
    _ ≤ (2^4*(q+1))*(l*d*b) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

lemma width (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) :
    4*(2*2^(depth r)*scale m (r+1) +
      2^(depth r)*(blocks r*(2*chunk m r+1)*scale m (r+1))) ≤ 2^(shift m r) := by
  refine (width_base _ _ _ _ (by unfold blocks;exact Nat.one_le_two_pow)).trans ?_
  have hf : chunk m r + 1 ≤ 2^(chunk m r) := Nat.lt_two_pow_self
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (chunk_next hm hr)).trans ?_
  unfold blocks shift depth
  simp only [← pow_add]
  have := chunk_large hm hr
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma build (hm : 20 ≤ m) (hr : r ≤ 18*(m+1)) (hp : 1 ≤ J)
    (hj : J ≤ 2^(18*(m+1))) :
    Step r (expCap m) (scale m r) (scale m (r+1)) J (chunk m r) (blocks r) (shift m r) := by
  have h := chunk_large hm hr
  have h₁ : J+2 ≤ 2^(chunk m r) := by
    have ho : 1 ≤ 2^(18*(m+1)) := Nat.one_le_two_pow
    have hw : 2^(18*(m+1)+2) ≤ 2^(chunk m r) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hw
    omega
  have hu : 2 * chunk m r ≤ units r * chunk m r :=
    Nat.mul_le_mul_right _ (le_trans (by decide) (unit_bound r).1)
  refine ⟨hp,Nat.one_le_two_pow,scale_gap hm hr,?_,?_,block_length hm hr,width hm hr⟩
  · exact h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^(chunk m r) * 2^(chunk m r) := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    _ ≤ scale m r := by rw [← pow_add,← two_mul];exact Nat.pow_le_pow_right (by decide) hu

#print axioms build
end Cyclic.Orders.NearFour.Exact.Halve.Rates
end
