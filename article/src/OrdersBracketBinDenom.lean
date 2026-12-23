import OrdersAgreementDefs
import OrdersControlNewton
import Mathlib.Data.Nat.Prime.Factorial

/-! Clear the denominator of a binomial polynomial by comparison
with a congruent integer argument, including negative arguments. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Vertical
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d s p k m D : ℕ}

open Nil.Period

def fall (D u : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => fall D u j * (u - j*D)

lemma fall_cast (D u : ℤ) (x : ℝ) (hx : D*x = u) (m : ℕ) :
    (fall D u m : ℝ) = (m.factorial : ℝ) * (D^m * bin m x) := by
  induction m with
  | zero => simp [fall]
  | succ m ih =>
    rw [fall,Int.cast_mul,ih,Int.cast_sub,Int.cast_mul,Int.cast_natCast,← hx,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,bin_succ,pow_succ]
    field_simp

lemma fall_congr {D u v n : ℤ} (h : u ≡ v [ZMOD n]) (m : ℕ) :
    fall D u m ≡ fall D v m [ZMOD n] := by
  induction m with
  | zero => exact Int.ModEq.refl _
  | succ m ih => exact ih.mul (h.sub (Int.ModEq.refl _))

lemma factorial_dvd_fall (D : ℤ) (u : ℤ) (m : ℕ) (hc : IsCoprime D (m.factorial : ℤ)) :
    (m.factorial : ℤ) ∣ fall D u m := by
  obtain ⟨a,b,h⟩ := hc
  let t := a*u
  have ht : u ≡ D*t [ZMOD (m.factorial : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(b*u),?_⟩
    unfold t
    linear_combination u * h
  apply Int.modEq_zero_iff_dvd.mp
  apply (fall_congr ht m).trans
  rw [Int.modEq_zero_iff_dvd]
  obtain ⟨z,hz⟩ := bin_int m t
  refine ⟨D^m*z,?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [fall_cast D (D*t) t (by push_cast; rfl),hz]
  push_cast
  rfl

theorem bin_cleared (h : D.Coprime m.factorial) (x : ℝ)
    (hx : ∃ u : ℤ, D*x = u) : ∃ z : ℤ, (D:ℝ)^m * bin m x = z := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨z,hz⟩ := factorial_dvd_fall D u m h.isCoprime
  have he := fall_cast D u x (by simpa using hu) m
  rw [hz] at he
  push_cast at he
  exact ⟨z,mul_left_cancel₀ (by exact_mod_cast (Nat.factorial_pos m).ne') he.symm⟩

theorem bin_multiple (h : D.Coprime m.factorial) (hm : 1 ≤ m) (u : ℤ)
    (hu : (D:ℤ) ∣ u) : ∃ z : ℤ, bin m (u:ℝ) = (D:ℝ)*z := by
  obtain ⟨v,hv⟩ := bin_int m u
  have hd : (D:ℤ) ∣ fall 1 u m := by
    have he : u ≡ 0 [ZMOD (D:ℤ)] := Int.modEq_zero_iff_dvd.mpr hu
    have hz : fall 1 0 m = 0 := by
      apply Int.cast_injective (α := ℝ)
      rw [fall_cast 1 0 0 (by simp)]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp
    apply Int.modEq_zero_iff_dvd.mp
    exact (fall_congr (D := 1) he m).trans (by rw [hz])
  have he : fall 1 u m = (m.factorial : ℤ) * v := by
    apply Int.cast_injective (α := ℝ)
    rw [fall_cast 1 u u (by simp),hv]
    simp
  rw [he] at hd
  obtain ⟨z,hz⟩ := h.isCoprime.dvd_of_dvd_mul_left hd
  exact ⟨z,by rw [hv,hz]; push_cast; rfl⟩

theorem bin_primary [Fact (Nat.Prime p)] (hp : m < p) (a : ℕ) (u : ℤ) :
    ∃ z : ℤ, (p:ℝ)^(a*m) * bin m (u/(p:ℝ)^a) = z := by
  have h := (Fact.out : Nat.Prime p)
  have hc := (h.coprime_factorial_of_lt hp).pow_left a
  have hn : (p:ℝ)^a ≠ 0 := pow_ne_zero a (by exact_mod_cast h.ne_zero)
  rw [pow_mul,← Nat.cast_pow]
  apply bin_cleared hc
  exact ⟨u,by rw [mul_div_cancel₀ _ (by simpa using hn)]⟩

#print axioms bin_cleared
#print axioms bin_multiple
#print axioms bin_primary
end Cyclic.Orders.Agreement.Vertical
end
