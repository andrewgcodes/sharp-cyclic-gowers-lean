import CubeHierarchy

/-! §7.1. Apply metric_mixed at radius zero to the fibres of the defect.
The density exponent controls the eventual tag set; only the length of
the signed span uses the alphabet bound. -/

noncomputable section

open Finset
open scoped Classical Pointwise

namespace Cyclic.Short.Individual
open Cube Counting
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n : ℕ} {K : ℝ}

def exactBalls (V : Type) [AddCommGroup V] : Balls V where
  near _ x := x = 0
  zero _ := rfl
  inv := by rintro _ _ rfl; exact neg_zero
  mono := by exact fun _ h => h
  triangle := by rintro _ _ _ _ rfl rfl; exact zero_add 0

theorem popular_defect (f : H → V) (hk : 0 < K) (hdef : len (defects f) ≤ K) :
    ∃ c : V, 1/K * size H ^ 2 ≤ num (fun z : H × H => defect f z.1 z.2 = c) := by
  let P (c : V) (z : H × H) := defect f z.1 z.2 = c
  have he : (1:ℝ)/1 ≤ pr (fun z => ∃ c ∈ defects f, P c z) := by
    rw [div_one, ← pr_true (H × H)]
    exact pr_mono fun z _ => ⟨_, defect_mem f z.1 z.2, rfl⟩
  obtain ⟨c,_,hc⟩ := pr_claim _ P hk hdef (by norm_num) he
  rw [one_mul, le_pr, size_prod, ← sq] at hc
  exact ⟨c,hc⟩

theorem log_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ 2^n) : Real.log x ≤ n := by
  refine (Real.log_le_log hx hu).trans ?_
  rw [Real.log_pow]
  have he : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) he

theorem metric_length {m : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hm : 0 < m) (hu : (m : ℝ) ≤ 2^n) :
    (200000*(36*Real.log (K^4) + Real.log (m : ℝ)))^8000 ≤ (↑(n^208000) : ℝ) := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hk' := log_bound (by linarith : 0 < K) hkn
  have hm' := log_bound (by linarith : (0:ℝ) < m) hu
  rw [Real.log_pow, Nat.cast_pow, show 208000 = 26*8000 by rfl, pow_mul]
  apply pow_le_pow_left₀
  · have : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmr
    positivity
  · push_cast
    refine le_trans (b := 29000000 * (n : ℝ)) (by linarith only [hk',hm']) ?_
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact le_trans (by norm_num : (29000000:ℝ) ≤ 2^25)
      (pow_le_pow_left₀ (by norm_num) hn' _)

theorem metric_cover (f : H → V) (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hdef : len (defects f) ≤ K) (him : len (values f) ≤ 2^n) :
    ∃ (S : Finset H) (x₀ : H) (T : Finset V) (q : ℕ),
      x₀ ∈ S ∧ size H ≤ K^288308 * len S ∧ T.card ≤ n^208000 ∧
      ∀ x ∈ S, (exactBalls V).spans T q (f x - f x₀) := by
  have hk0 : 0 < K := by linarith
  obtain ⟨c,hc⟩ := popular_defect f hk0 hdef
  let E := fun z : H × H => defect f z.1 z.2 = c
  let J := fun x => -f (-x) - c
  have h (i j : H) (he : E (i,j)) :
      True ∧ (exactBalls V).near 1 (f i + f j + J (0-i-j)) := by
    refine ⟨trivial,?_⟩
    change f i + f j + (-f (-(0-i-j)) - c) = 0
    rw [show -(0-i-j) = i+j by abel, ← show defect f i j = c from he, defect]
    abel
  have hmix := metric_mixed (exactBalls V) (fun _ => True) f f J 0 E (1/K)
    (one_div_pos.mpr hk0) hc h
  have hk4 : 2 ≤ K^4 := hk.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 1 ≤ 4))
  have heq : max 2 (1/(1/K)^4) = K^4 := by
    rw [one_div, one_div, inv_pow, inv_inv, max_eq_right hk4]
  dsimp only at hmix
  rw [heq] at hmix
  obtain ⟨P,x₀,T,Q,_,hS,hx,hQ,hT,_,hs⟩ := hmix
  have hsizes : symbols (fun _ => True) f = (values f).card := by simp [symbols,values]
  rw [hsizes] at hQ
  refine ⟨univ.filter P,x₀,T,64*Q,mem_filter.mpr ⟨mem_univ _,hx⟩,?_,?_,
    fun x hx' => hs x (mem_filter.mp hx').2⟩
  · have hexp : Real.exp (-(72077 * Real.log (K^4))) = (K^288308)⁻¹ := by
      rw [Real.exp_neg, show (72077 : ℝ) = (↑(72077 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), ← pow_mul]
    rw [hexp, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm (num P)] at hS
    exact hS
  · have hm := card_pos.mpr (show (values f).Nonempty from ⟨_,value_mem f 0⟩)
    exact hT.trans (Nat.cast_le (α := ℝ) |>.mp
      (hQ.trans (metric_length hn hk hkn hm him)))

#print axioms popular_defect
#print axioms metric_cover

end Cyclic.Short.Individual
end
