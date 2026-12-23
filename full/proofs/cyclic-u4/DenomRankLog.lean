import DenomRank
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Real alphabet, error and density parameters for the sharp rank
estimate, with all logarithms and exponentials to base two. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Rank
open Counting Cube Exact
open Partners.Rank (Mixed Individual RowCoverRank RowsRank)
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {a b c d e k L n r s C : ℕ} {K : ℝ}


def bits (x : ℝ) : ℕ := ⌈Real.logb 2 x⌉₊

theorem bits_lower {x : ℝ} (hx : 0 < x) : x ≤ 2^(bits x) := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil (Real.logb 2 x))
  rw [Real.rpow_logb (by norm_num) (by norm_num) hx,Real.rpow_natCast] at h
  exact h

theorem bits_upper {x : ℝ} (hx : 1 ≤ x) : (bits x:ℝ) ≤ Real.logb 2 (2*x) := by
  rw [Real.logb_mul (by norm_num) (by linarith : x ≠ 0),Real.logb_self_eq_one (by norm_num),
    add_comm]
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hx)).le

theorem int_abs (z : ℤ) : |(z:ℝ)| = (z.natAbs:ℝ) := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem side_real {z : ℤ} {X : ℝ} (h : z.natAbs ≤ 2^(n^C)) (hn : (n:ℝ) ≤ X) :
    |(z:ℝ)| ≤ (2:ℝ)^(X^C) := by
  rw [int_abs]
  calc
    _ ≤ (2:ℝ)^(n^C) := by exact_mod_cast h
    _ = (2:ℝ)^((n:ℝ)^C) := by rw [← Nat.cast_pow,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _)

/-- The upper bound for bounded labels with a prescribed error box.
The coefficient of the original rank d is exactly one. -/
theorem box_error_log (mixed : Mixed) (ind : Individual) (rows : RowsRank) :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (A : H → Prop) (q : H → V) (d : ℕ) (K M B : ℝ) (P : Fin d → V),
      2 ≤ K → 1 ≤ M → 1 ≤ B → (Cyclic.symbols A q : ℝ) ≤ M →
      size H^4/K ≤ num (fun u : Box H => internal A u ∧
        ∃ z : Fin d → ℤ, (∀ j, |(z j:ℝ)| ≤ B) ∧ delta q u = ∑ j, z j • P j) →
      ∃ r : ℕ, (r:ℝ) ≤ d+C*(Real.logb 2 (2*K))^2 ∧
        ∃ (W : Fin r → V) (S : Finset H), size H/K^C ≤ len S ∧
          ∀ x ∈ S, A x ∧ ∃ z : Fin r → ℤ,
            (∀ j, |(z j:ℝ)| ≤ (2:ℝ)^((2+d+Real.logb 2 (2*B*M*K))^C)) ∧
              q x = ∑ j, z j • W j := by
  obtain ⟨C,hC⟩ := box_error mixed ind rows
  refine ⟨C,?_⟩
  intro H V _ _ _ _ A q d K M B P hk hm hb hs he
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hbm : 1 ≤ B*M := one_le_mul_of_one_le_of_one_le hb hm
  have ht : 1 ≤ B*M*K := one_le_mul_of_one_le_of_one_le hbm hk'
  have hkm : K ≤ B*M*K := le_mul_of_one_le_left kp.le hbm
  have hmm : M ≤ B*M*K := (le_mul_of_one_le_left (by linarith) hb).trans
    (le_mul_of_one_le_right (by linarith) hk')
  have hbb : B ≤ B*M*K := (le_mul_of_one_le_right (by linarith) hm).trans
    (le_mul_of_one_le_right (by linarith) hk')
  let L := bits K
  let n := 2+d+bits (B*M*K)
  have hL : 1 ≤ L := Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) (by linarith : 1 < K))
  have hn : 2 ≤ n := by unfold n; omega
  have hd : d ≤ n := by unfold n; omega
  have hLn : L ≤ n := (Nat.ceil_mono (Real.logb_le_logb_of_le
    (by norm_num : (1:ℝ) < 2) kp hkm)).trans (Nat.le_add_left _ _)
  have ht' : B*M*K ≤ 2^n := (bits_lower (by linarith : 0 < B*M*K)).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hs' : Cyclic.symbols A q ≤ 2^n := by exact_mod_cast hs.trans (hmm.trans ht')
  have hb' := hbb.trans ht'
  have hN : (n:ℝ) ≤ 2+d+Real.logb 2 (2*B*M*K) := by
    simp only [n,Nat.cast_add,Nat.cast_ofNat]
    rw [show 2*B*M*K = 2*(B*M*K) by ring]
    exact add_le_add le_rfl (bits_upper ht)
  have he' : size H^4/K ≤ num (Scalar.boxed A q n P) := by
    apply he.trans
    apply num_mono
    rintro u ⟨ha,z,hz,hz'⟩
    refine ⟨ha,z,fun j => ?_,hz'⟩
    have hh := (hz j).trans hb'
    rw [int_abs] at hh
    exact_mod_cast hh
  obtain ⟨r,hr,W,S,hS,hq⟩ := hC H V A q n L d K P hn hL hLn hd hk (bits_lower kp) hs' he'
  refine ⟨r,?_,W,S,hS,?_⟩
  · have h : (r:ℝ) ≤ d+C*(L:ℝ)^2 := by exact_mod_cast hr
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (bits_upper hk') 2) (Nat.cast_nonneg C)))
  · intro x hx
    obtain ⟨ha,z,hz,hz'⟩ := hq x hx
    exact ⟨ha,z,fun j => side_real (hz j) hN,hz'⟩

#print axioms box_error_log
end Cyclic.Denom.Rank
end
