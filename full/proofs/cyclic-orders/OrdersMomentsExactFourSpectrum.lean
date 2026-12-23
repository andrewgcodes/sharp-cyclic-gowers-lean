import OrdersMomentsExactFourDigits
import OrdersFibreExactFourCenter

/-! A short evaluation vector models a large Fourier coefficient of the
kernel fibre. This substitutes a finite Parseval bound for covolumes. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

open Gowers
open scoped ComplexConjugate
variable {p d : ℕ} [NeZero p]

def polar (S : Finset (ZMod p)) : Finset (ZMod p) :=
  univ.filter fun a => ∀ x ∈ S, |center (a*x)| ≤ 1/16

def indicator (S : Finset (ZMod p)) (x : ZMod p) : ℂ := if x ∈ S then 1 else 0

lemma polar_hat {S : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ polar S) :
    (S.card:ℝ)/p * (1/2) ≤ ‖hat (indicator S) a‖ := by
  have h (x) (hx : x ∈ S) : 1/2 ≤ (chi a x).re := by
    have he := (Complex.abs_re_le_norm _).trans
      ((chi_center_le a x).trans (mul_le_mul_of_nonneg_left ((mem_filter.mp ha).2 x hx)
        (by norm_num)))
    rw [Complex.sub_re,Complex.one_re] at he
    linarith [(abs_le.mp he).1]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [hat,Complex.re_expect,Fintype.expect_eq_sum_div_card,ZMod.card,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _ ∈ S, (1/2:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (chi a x).re := sum_le_sum h
    _ = _ := by simp [indicator,ite_mul,sum_ite_mem,apply_ite Complex.re]

lemma polar_card {S : Finset (ZMod p)} (hs : S.Nonempty) :
    (polar S).card * S.card ≤ 4 * p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hs' : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have h : (polar S).card * ((S.card:ℝ)/p * (1/2))^2 ≤ (S.card:ℝ)/p := by
    calc
      _ = ∑ _ ∈ polar S, ((S.card:ℝ)/p * (1/2))^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ a ∈ polar S, ‖hat (indicator S) a‖^2 :=
        sum_le_sum (fun _ ha => pow_le_pow_left₀ (by positivity) (polar_hat ha) _)
      _ ≤ ∑ a, ‖hat (indicator S) a‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = _ := by
        rw [parseval,Fintype.expect_eq_sum_div_card,ZMod.card]
        simp [indicator,apply_ite norm,ite_pow]
  field_simp at h
  have hh : ((polar S).card:ℝ)*S.card ≤ 4*p := by nlinarith only [h]
  exact_mod_cast hh

lemma polar_zero (S : Finset (ZMod p)) : 0 ∈ polar S := by simp [polar]

lemma polar_mem {U : Fin d → ZMod p} {S : Finset (ZMod p)} {a : Z d}
    (h : ∀ x ∈ S, |(pair a (gridLift U x):ℝ)| ≤ p * (1/16 : ℝ)) :
    frequency U a ∈ polar S := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro x hx
  have ht := h x hx
  rw [pair_center U a x (by linarith),abs_mul,abs_of_pos hp] at ht
  exact le_of_mul_le_mul_left ht hp

#print axioms polar_card
end Saturate
end Cyclic.Orders.NearFour.Exact
end
