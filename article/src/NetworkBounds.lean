import NetworkPropagate

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

lemma levels_bound (hn : 2 ≤ n) : n+10 ≤ n^4 := by
  have h : 6 ≤ n^3 := (show 6 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hn _)
  rw [pow_succ]
  exact (show n+10 ≤ 6*n by omega).trans (Nat.mul_le_mul_right n h)

lemma plus_bound {a b r : ℕ} (hn : 2 ≤ n) (ha : a ≤ n^r) (hb : b ≤ n^r) :
    a+b ≤ n^(r+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add ha hb).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ hn))

lemma length_bound (hn : 2 ≤ n) (hd : d ≤ n) : budget n (n+10) * d ≤ n^42 := by
  have hp : 0 < n := by omega
  have hw := width_le hn
  have h₁ : width n ≤ n^40 := hw.trans (Nat.pow_le_pow_right hp (by decide))
  have h₂ : (n + 10) * (4 * (width n * width n)) ≤ n^40 := by
    have h₄ : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
    exact (Nat.mul_le_mul (levels_bound hn)
      (Nat.mul_le_mul h₄ (Nat.mul_le_mul hw hw))).trans_eq (by ring)
  exact (Nat.mul_le_mul (plus_bound hn h₁ h₂) hd).trans_eq (by ring)

lemma growth_bound (hn : 2 ≤ n) : growth n ≤ 2^(n^24) := by
  have hp : 0 < n := by omega
  have h₁ : n^5 * width n ≤ n^22 :=
    (Nat.mul_le_mul_left _ (width_le hn)).trans_eq (by ring)
  have h₂ : n ≤ n^22 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hp (show 1 ≤ 22 by decide))
  have h₃ : n^5 ≤ n^22 := Nat.pow_le_pow_right hp (by decide)
  have h₄ : n+1 ≤ n^22 := by
    have he : 2 * n ≤ n^2 := (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
    exact (show n+1 ≤ 2*n by omega).trans (he.trans (Nat.pow_le_pow_right hp (by decide)))
  have h₅ : 1 + 2^n ≤ 2^(n+1) := by
    have h : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ]
    omega
  unfold growth
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.mul_le_mul_left _ h₅))).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := plus_bound hn (plus_bound hn h₁ h₂) (plus_bound hn h₃ h₄)
  rw [← add_assoc (n^5 * width n)]
  exact h

lemma cost_bound (hn : 2 ≤ n) : cost n (n+10) ≤ 2^(n^42) := by
  have hp : 0 < n := by omega
  have h₁ : n^24 * (n+10) ≤ n^28 := (Nat.mul_le_mul_left _ (levels_bound hn)).trans_eq (by ring)
  have h₂ : n ≤ n^28 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hp (show 1 ≤ 28 by decide))
  unfold cost
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (growth_bound hn) _)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    ((plus_bound hn h₁ h₂).trans (Nat.pow_le_pow_right hp (by decide)))

#print axioms length_bound
#print axioms cost_bound

end Cyclic.Network
end
