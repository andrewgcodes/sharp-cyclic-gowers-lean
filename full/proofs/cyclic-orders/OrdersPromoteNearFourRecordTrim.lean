import OrdersCoefficientsNearFourRecord
import OrdersPartnersNearBinary
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The high entropy law has a large set of light atoms. Conditioning
the first leaf only will suffice for the Fourier estimate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Record
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {I H : Type} [Fintype I] [Nonempty I] [Fintype H] [Nonempty H]
  {L C : ℕ}

lemma log2_lo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
lemma log2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]

lemma exp_dyadic {x : ℝ} {n : ℕ} (h : 2*x ≤ n) : Real.exp x ≤ (2:ℝ)^n := by
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
  linarith only [h,mul_le_mul_of_nonneg_left log2_lo (Nat.cast_nonneg n)]

lemma card_ratio (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (h : Fintype.card X ≤ 2^L * Fintype.card Y) :
    Real.log (Fintype.card X) ≤ Real.log (Fintype.card Y) + L := by
  have hc : (Fintype.card X:ℝ) ≤ (2:ℝ)^L * Fintype.card Y := by exact_mod_cast h
  apply (Real.log_le_log (by positivity) hc).trans
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,add_comm]
  exact add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) log2_hi)

theorem popular (μ : Law I) (hL : 1 ≤ L)
    (hd : Real.log (Fintype.card I) - μ.H ≤ 1000*L) (hC : 10001*L ≤ C)
    {S : I → Prop} (hs : 1/2 ≤ μ.probability S) : eps C ≤ Cube.pr S := by
  refine le_trans ?_ (μ.mass_transfer S hs)
  rw [eps,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  apply exp_dyadic
  have hc : 10001*(L:ℝ) ≤ C := by exact_mod_cast hC
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  linarith only [hl,hc,hd]

lemma heavy_uniform (μ : Law I) (b : ℕ) :
    (Law.unif I).probability (fun i => (2:ℝ)^b/Fintype.card I < μ.mass i) ≤
      Real.exp (-((b:ℝ) * Real.log 2)) := by
  let A := fun i => (2:ℝ)^b/Fintype.card I < μ.mass i
  have ht : ∑ _i ∈ univ.filter A, ((2:ℝ)^b/Fintype.card I) ≤ 1 := by
    refine (sum_le_sum fun i hi => (show (2:ℝ)^b/Fintype.card I < μ.mass i from
      (mem_filter.mp hi).2).le).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => μ.nn i)).trans_eq μ.total
  rw [sum_const,nsmul_eq_mul] at ht
  rw [Law.unif_prob,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
    ← one_div,le_div_iff₀ (by positivity)]
  change ((univ.filter A).card:ℝ) / Fintype.card I * 2^b ≤ 1
  rwa [div_mul_eq_mul_div,mul_div_assoc]

lemma light_mass (μ : Law I) (hL : 1 ≤ L)
    (hd : Real.log (Fintype.card I) - μ.H ≤ 1000*L) :
    3/4 ≤ μ.probability (fun i => μ.mass i ≤ (2:ℝ)^(10000*L)/Fintype.card I) := by
  let S := fun i => (2:ℝ)^(10000*L)/Fintype.card I < μ.mass i
  have h := Near.binary (sublaw_unif μ) S (heavy_uniform μ (10000*L))
  rw [Law.KL_unif] at h
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h' : (10000*(L:ℝ))*Real.log 2 * μ.probability S ≤ 1000*L+1 := by
    push_cast at h
    exact h.trans (add_le_add hd log2_hi)
  have hh : μ.probability S ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < (10000*(L:ℝ))*Real.log 2 from
      mul_pos (by positivity) (by linarith only [log2_lo]))
    linarith only [h',hl,mul_le_mul_of_nonneg_left log2_lo (Nat.cast_nonneg L)]
  have hp := μ.prob_not S
  rw [show (fun i => μ.mass i ≤ (2:ℝ)^(10000*L)/Fintype.card I) = (fun i => ¬S i)
    from funext fun _ => propext not_lt.symm,hp]
  linarith

theorem trim (μ : Law I) (hL : 1 ≤ L)
    (hd : Real.log (Fintype.card I) - μ.H ≤ 1000*L) (hC : 10001*L ≤ C)
    (hH : Fintype.card H ≤ 2^L * Fintype.card I) :
    ∃ R : I → Prop, 3/4 ≤ μ.probability R ∧
      ∀ i, R i → μ.mass i ≤ (2:ℝ)^C / Fintype.card H := by
  refine ⟨_, light_mass μ hL hd,fun i hi => hi.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (Fintype.card H:ℝ) ≤ (2:ℝ)^L*Fintype.card I := by exact_mod_cast hH
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(10000*L))).trans
  rw [← mul_assoc,← pow_add]
  gcongr
  · norm_num
  omega

#print axioms trim
#print axioms popular
end Cyclic.Orders.NearFour.Metric.Record
end
