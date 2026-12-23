import ShortLiftChar
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Many divisors with a short common multiple. Bertrand's postulate
supplies one new prime in each successive dyadic interval. -/

open Finset
namespace Cyclic.Short.Lift
set_option autoImplicit false

theorem many_divisors (m : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(m^2) ∧ D.divisors.card = 2^m ∧
      ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 2^m := by
  induction m with
  | zero =>
    refine ⟨1,by decide,by decide,by simp,?_⟩
    intro p hp hd
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | succ m ih =>
    obtain ⟨D,hD,hsize,hcard,hp⟩ := ih
    obtain ⟨q,hq,hlt,hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (2^m) (by positivity)
    rw [← pow_succ'] at hq'
    have hc : q.Coprime D := hq.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (hp q hq h)
    refine ⟨D*q,Nat.mul_pos hD hq.pos,?_,?_,?_⟩
    · refine (Nat.mul_le_mul hsize hq').trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    · rw [hc.symm.card_divisors_mul,hcard,hq.divisors,pow_succ]
      simp [Ne.symm hq.ne_one]
    · intro p hprime hd
      rcases hprime.dvd_mul.mp hd with h | h
      · exact (hp _ hprime h).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      · exact (Nat.le_of_dvd hq.pos h).trans hq'

/-- A denominator fixed solely by the input size parameter.
The density exponent 360385 is from weighted_compression. -/
theorem choose_divisors {n : ℕ} (hn : 2 ≤ n) :
    ∃ D : ℕ, 0 < D ∧ D < 2^(n^50) ∧
      2 * (((2:ℝ)^n)^360385)^2 < (D.divisors.card : ℝ) := by
  obtain ⟨D,hD,hs,hc,_⟩ := many_divisors (800000*n)
  have hm : 800000*n ≤ n^21 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 800000 ≤ 2^20).trans (Nat.pow_le_pow_left hn _))
  have he : (800000*n)^2 < n^50 := by
    refine (Nat.pow_le_pow_left hm 2).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right hn (by decide)
  refine ⟨D,hD,hs.trans_lt (Nat.pow_lt_pow_right (by decide) he),?_⟩
  rw [hc,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,← pow_succ']
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

#print axioms choose_divisors

end Cyclic.Short.Lift
