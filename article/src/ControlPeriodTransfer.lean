import ControlPeriodResolve
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The cyclic inverse theorem conditional only on the prime inverse bound

Taking n just above log₂(2/δ) absorbs the fixed finite transfer loss.
A single enlarged absolute exponent then covers dimension and correlation.
-/
noncomputable section
namespace Cyclic.Control.Period
open Coord Gowers
set_option autoImplicit false
variable {δ : ℝ} {C n : ℕ}

lemma choose_scale (hδ : 0 < δ) (hu : δ ≤ 1) :
    1 ≤ Real.logb 2 (2/δ) ∧
    ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ) ≤ Real.logb 2 (2/δ) * 12 ∧
      1/(2:ℝ)^n ≤ δ/1024 ∧ (δ/2)^12 ≤ 1/(2:ℝ)^n := by
  let t := Real.logb 2 (2/δ)
  have hpos : 0 < 2/δ := by positivity
  have h1 : 1 ≤ t := by
    rw [show t = _ from rfl,Real.le_logb_iff_rpow_le (by norm_num) hpos,
      Real.rpow_one,le_div_iff₀ hδ]
    linarith
  let m := ⌈t⌉₊
  have h2 : (m:ℝ) < t + 1 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  have hm : ((m+10:ℕ):ℝ) ≤ t * 12 := by push_cast; linarith
  have hl : 2/δ ≤ (2:ℝ)^m := by
    rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) hpos]
    exact Nat.le_ceil t
  have hh : (2:ℝ)^(m+10) ≤ (2/δ)^12 := by
    have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hm
    rw [Real.rpow_natCast,show t * 12 = t * (↑(12:ℕ):ℝ) by norm_num,
      Real.rpow_mul_natCast (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hpos] at he
    exact he
  refine ⟨h1,m+10,by omega,hm,?_,?_⟩
  · have h := (div_le_iff₀ hδ).mp hl
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(m+10)),pow_add]
    linarith
  have he := one_div_le_one_div_of_le (by positivity) hh
  rw [one_div,← inv_pow,inv_div] at he
  exact he

def finalExponent (C : ℕ) : ℕ := 2^32 * 12^(C*4) + C*4 + 12*(801*C+3202)

lemma final_dim {t : ℝ} (h1 : 1 ≤ t) (hn : (n:ℝ) ≤ t*12) :
    ((2^32*(n^C)^4:ℕ):ℝ) ≤ finalExponent C * t^finalExponent C := by
  have h : 2^32 * 12^(C*4) ≤ finalExponent C := by unfold finalExponent; omega
  have h' : (2:ℝ)^32 * 12^(C*4) ≤ finalExponent C := by exact_mod_cast h
  have hh : C*4 ≤ finalExponent C := by unfold finalExponent; omega
  have ht := zero_le_one.trans h1
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← pow_mul]
  calc
    _ ≤ (2:ℝ)^32 * (t*12)^(C*4) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
    _ = (2:ℝ)^32 * 12^(C*4) * t^(C*4) := by rw [mul_pow,mul_comm (t^_),← mul_assoc]
    _ ≤ _ := mul_le_mul h' (pow_le_pow_right₀ h1 hh) (by positivity) (by positivity)

lemma final_corr (hδ : 0 < δ) (hu : δ ≤ 1) (hc : (δ/2)^12 ≤ 1/(2:ℝ)^n) :
    (δ/2)^finalExponent C ≤ 1/(2:ℝ)^(n*(801*C+3202)) := by
  have he : 12*(801*C+3202) ≤ finalExponent C := Nat.le_add_left _ _
  have h : δ/2 ≤ 1 := by linarith
  apply le_trans (pow_le_pow_of_le_one (by positivity) h he)
  rw [pow_mul,pow_mul (2:ℝ),← one_pow (801*C+3202) (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity) hc _

theorem inverse_of_prime
    (hprime : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
      PrimeBound (fun p => Test (H := ZMod p) (n^C)) P (1/(2:ℝ)^n) (1/(2:ℝ)^(n*C))) :
    ∃ C : ℕ, ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (f : ZMod N → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ U 4 f →
      ∃ D : ℕ, (D : ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧ Target D ((δ/2)^C) f := by
  obtain ⟨C,hC⟩ := hprime
  refine ⟨finalExponent C,?_⟩
  intro N _ δ hδ hu f hf h
  obtain ⟨h1,n,hn,hn',hl,hc⟩ := choose_scale hδ hu
  exact ⟨_,final_dim h1 hn', (dyadic (C := C) hC hn hl hf h).mono le_rfl
    (final_corr hδ hu hc)⟩

#print axioms choose_scale
#print axioms final_dim
#print axioms final_corr
#print axioms inverse_of_prime
end Cyclic.Control.Period
