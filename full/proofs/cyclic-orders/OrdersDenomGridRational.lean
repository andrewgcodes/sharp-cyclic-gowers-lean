import OrdersDenomGridBits
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rounding to rationals of bounded denominator is exactly additive
on a tested triple. The threshold depends only on the denominator bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.DenomGrid
open Finset Function
open scoped Classical BigOperators
set_option autoImplicit false
variable {Q : ℕ} {ζ x y z : ℝ}

def Near (Q : ℕ) (ζ x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |x - a / (q:ℝ)| ≤ ζ

theorem Near.exists_rat (h : Near Q ζ x) :
    ∃ r : ℚ, r.den ≤ Q ∧ |x - r| ≤ ζ := by
  obtain ⟨q,hq,hQ,a,ha⟩ := h
  refine ⟨Rat.divInt a q,(Nat.le_of_dvd hq (Int.natCast_dvd_natCast.mp (Rat.den_dvd a q))).trans hQ,?_⟩
  simpa only [Rat.cast_divInt,Int.cast_natCast] using ha

def rat (Q : ℕ) (ζ x : ℝ) : ℚ :=
  if h : Near Q ζ x then h.exists_rat.choose else 0

theorem Near.spec (h : Near Q ζ x) :
    (rat Q ζ x).den ≤ Q ∧ |x - (rat Q ζ x:ℝ)| ≤ ζ := by
  rw [rat,dif_pos h]
  exact h.exists_rat.choose_spec

theorem rat_gap (r : ℚ) (h : |(r:ℝ)| * r.den < 1) : r = 0 := by
  by_contra hr
  have ht : (1:ℝ) ≤ |(r.num:ℝ)| := by exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hr)
  have he : (r:ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
  rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg r.den : (0:ℝ) ≤ _)] at ht
  exact (not_lt_of_ge ht) h

theorem rat_sub (hζ : 3 * ζ * (Q:ℝ)^3 < 1)
    (hx : Near Q ζ x) (hy : Near Q ζ y) (hz : Near Q ζ z) (he : x = y - z) :
    rat Q ζ x = rat Q ζ y - rat Q ζ z := by
  obtain ⟨h1,hx'⟩ := hx.spec
  obtain ⟨h2,hy'⟩ := hy.spec
  obtain ⟨h3,hz'⟩ := hz.spec
  let a := rat Q ζ x
  let b := rat Q ζ y
  let c := rat Q ζ z
  have hd : (a - (b - c)).den ≤ Q^3 := by
    have hbc : (b - c).den ≤ Q * Q :=
      (Nat.le_of_dvd (Nat.mul_pos b.den_pos c.den_pos) (Rat.sub_den_dvd b c)).trans
        (Nat.mul_le_mul h2 h3)
    refine (Nat.le_of_dvd (Nat.mul_pos a.den_pos (b-c).den_pos) (Rat.sub_den_dvd a (b-c))).trans ?_
    rw [show Q^3 = Q * (Q * Q) by ring]
    exact Nat.mul_le_mul h1 hbc
  have ha : |((a - (b - c) : ℚ) : ℝ)| ≤ 3 * ζ := by
    rw [Rat.cast_sub,Rat.cast_sub]
    change |x - (a:ℝ)| ≤ ζ at hx'
    change |y - (b:ℝ)| ≤ ζ at hy'
    change |z - (c:ℝ)| ≤ ζ at hz'
    rw [abs_le] at hx' hy' hz' ⊢
    constructor <;> linarith
  apply sub_eq_zero.mp
  apply rat_gap
  exact lt_of_le_of_lt (mul_le_mul ha (by exact_mod_cast hd) (by positivity)
    ((abs_nonneg _).trans ha)) hζ

theorem Near.scale (hx : Near Q ζ x) {q : ℕ} (hq : (rat Q ζ x).den ∣ q) :
    ∃ a : ℤ, |(q:ℝ) * x - a| ≤ q * ζ := by
  obtain ⟨k,hk⟩ := hq
  let r := rat Q ζ x
  have he : (q:ℝ) * (r:ℝ) = ((r.num * k : ℤ):ℝ) := by
    have he' : (r.den:ℝ) * (r:ℝ) = r.num := by exact_mod_cast Rat.den_mul_eq_num r
    change q = r.den * k at hk
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_right_comm,he']
  refine ⟨r.num*k,?_⟩
  rw [← he,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
  exact mul_le_mul_of_nonneg_left hx.spec.2 (Nat.cast_nonneg _)

#print axioms rat_sub
#print axioms Near.scale
end Cyclic.Orders.NearFour.Exact.DenomGrid
end
