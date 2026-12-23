import OrdersMomentsExactFourAnnihilator

/-! Dyadic ledger for the saturation argument. The auxiliary radix
packing box may be huge; its size cancels before this ledger. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {A n d : ℕ}

def baseBits (A n : ℕ) := (A+1)*n
def modBits (A n : ℕ) := (A+7)*n
def fibreBits (A n d : ℕ) := (baseBits A n+1)*d + A*n^3
def rowFactor (A : ℕ) := (A+7)*A+(A+2)*A+A+2
def factor (A : ℕ) := rowFactor A + 2*A + (A+8)
def threshold (A n : ℕ) := 2^fibreBits A n (A*n^2) * (2*(A*n^2)+5)^(A*n^2) + 1

lemma rank_size (_hA : 1 ≤ A) (hn : 2 ≤ n) (hd : d ≤ A*n^2) :
    d ≤ 2^((A+2)*n) := by
  have h : A ≤ 2^(A*n) := (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans
    Nat.lt_two_pow_self.le
  rw [add_mul,pow_add,mul_comm 2 n,pow_mul 2 n 2]
  exact hd.trans (Nat.mul_le_mul h (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

lemma mod_size (hA : 1 ≤ A) (hn : 2 ≤ n) (hd : d ≤ A*n^2) :
    16*d ≤ 2^modBits A n := by
  have h : (16:ℕ) ≤ 2^(5*n) := le_trans (by decide : 16 ≤ 2^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [modBits,show A+7 = 5+(A+2) by omega,add_mul,pow_add]
  exact Nat.mul_le_mul h (rank_size hA hn hd)

lemma digit_radius (hA : 1 ≤ A) (hn : 2 ≤ n) (hd : d ≤ A*n^2) :
    ((d:ℝ)+1)*((2^n:ℕ):ℝ)*eps (factor A*n) < 1/2 := by
  let r := (A+2)*n
  have h₁ : d+1 ≤ 2^(1+r) := by
    rw [add_comm 1 r,pow_succ']
    exact (Nat.add_le_add (rank_size hA hn hd) (Nat.one_le_two_pow (n:=r))).trans_eq
      (two_mul _).symm
  have h₂ : (d+1)*2^n*2 < 2^(factor A*n) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right (2^n) h₁)) ?_
    rw [← pow_add,← pow_succ]
    apply Nat.pow_lt_pow_right (by decide)
    unfold r factor
    nlinarith [Nat.zero_le (rowFactor A * n)]
  rw [eps,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  have he : ((d:ℝ)+1)*((2^n:ℕ):ℝ)*2 < 2^(factor A*n) := by exact_mod_cast h₂
  linarith only [he]

lemma row_bits (hn : 2 ≤ n) (hd : d ≤ A*n^2) :
    modBits A n * d + (2 + fibreBits A n d) ≤ n*(rowFactor A*n^2) := by
  have h₁ : baseBits A n+1 ≤ (A+2)*n := by unfold baseBits; nlinarith
  unfold fibreBits modBits
  calc
    _ ≤ (A+7)*n*(A*n^2) + (2 + ((A+2)*n*(A*n^2) + A*n^3)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hd)
        (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul h₁ hd) _) _)
    _ ≤ _ := by
      unfold rowFactor
      have : 1 ≤ n^3 := Nat.one_le_pow _ _ (by omega)
      nlinarith only [this]

lemma total_rank (hd : d ≤ A*n^2) :
    rowFactor A*n^2 + d + d ≤ factor A*n^2 := by
  rw [factor,add_mul,add_mul]
  nlinarith [Nat.zero_le ((A+8)*n^2)]

lemma threshold_mono (hd : d ≤ A*n^2) :
    2^fibreBits A n d * (2*d+5)^d < threshold A n := by
  unfold threshold
  apply Nat.lt_add_one_of_le
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ?_) ?_
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _
  · exact (Nat.pow_le_pow_left (by omega : 2*d+5 ≤ 2*(A*n^2)+5) d).trans
      (Nat.pow_le_pow_right (by omega) hd)

#print axioms row_bits
end Saturate
end Cyclic.Orders.NearFour.Exact
end
