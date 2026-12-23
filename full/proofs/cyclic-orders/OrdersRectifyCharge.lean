import OrdersCoefficientsCharge
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import OrdersRectifyModal

/-! Any integer detected with fixed probability has bounded
size. A single lcm of the lower valuations tests the full charge
of a given prime. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (weight log_superset weight_nn avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I X G : Type} [Fintype I] [Nonempty I] [AddCommGroup G] {D Q : ℕ}

lemma payment (q : I → ℕ) (hq : ∀ i, q i ≠ 0) (hD : D ≠ 0)
    {α : ℝ} (h : ∀ t : ℕ, ¬ D ∣ t → α ≤ pr (fun i => ¬ q i ∣ t)) (p : ℕ)
    (hp : 0 < D.factorization p) :
    α ≤ pr (fun i => D.factorization p ≤ (q i).factorization p) := by
  let s := univ.filter fun i => (q i).factorization p < D.factorization p
  have h₀ : ∀ i ∈ s, q i ≠ 0 := fun i _ => hq i
  have h₁ : ¬ D ∣ s.lcm q := by
    intro he
    have hu := (Nat.factorization_le_iff_dvd hD (lcm_ne_zero_iff.mpr h₀)).mpr he p
    rw [factorization_lcm h₀] at hu
    exact hu.not_gt ((Finset.sup_lt_iff hp).mpr fun _ hi => (mem_filter.mp hi).2)
  apply (h _ h₁).trans
  exact Cube.pr_mono fun i hi => le_of_not_gt fun he =>
    hi (dvd_lcm (mem_filter.mpr ⟨mem_univ _,he⟩))

theorem charge_log (q : I → ℕ) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Q)
    (hD : D ≠ 0) {α : ℝ} (h : ∀ t : ℕ, ¬ D ∣ t → α ≤ pr (fun i => ¬ q i ∣ t)) :
    α * Real.log D ≤ Real.log Q := by
  let B := D * ∏ i, q i
  have hq' (i) := Nat.ne_of_gt (hq i).1
  have hB : B ≠ 0 := mul_ne_zero hD (prod_ne_zero_iff.mpr fun i _ => hq' i)
  let T := fun p i => D.factorization p ≤ (q i).factorization p
  let f := fun p i => weight D p * @ite ℝ (T p i) (Classical.propDecidable _) 1 0
  let μ := Law.unif I
  calc
    _ = ∑ p ∈ B.primeFactors, α*weight D p := by
      rw [← mul_sum,← log_superset hB hD (dvd_mul_right ..)]
    _ ≤ ∑ p ∈ B.primeFactors, μ.avg (f p) := by
      apply sum_le_sum
      intro p hp
      unfold f
      rw [Law.avg_smul,mul_comm α]
      rcases Nat.eq_zero_or_pos (D.factorization p) with he|he
      · simp [weight,he]
      exact mul_le_mul_of_nonneg_left (payment q hq' hD h p he) (weight_nn _ hp)
    _ = μ.avg (fun i => ∑ p ∈ B.primeFactors, f p i) := (avg_sum_finset μ _ f).symm
    _ ≤ Real.log Q := by
      apply Law.avg_of_le
      intro i _
      apply le_trans _ (Real.log_le_log (Nat.cast_pos.mpr (hq i).1) (Nat.cast_le.mpr (hq i).2))
      have hd : q i ∣ B := dvd_mul_of_dvd_right (dvd_prod_of_mem q (mem_univ i)) D
      rw [log_superset hB (hq' i) hd]
      apply sum_le_sum
      intro p hp
      unfold f
      split
      · rename_i ht
        rw [mul_one,weight,weight]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
          (Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
      rw [mul_zero]
      exact weight_nn _ hp

theorem charge (q : I → ℕ) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Q) (hD : D ≠ 0)
    (a : ℕ) (ha : 1 ≤ a)
    (h : ∀ t : ℕ, ¬ D ∣ t → 1/(a:ℝ) ≤ pr (fun i => ¬ q i ∣ t)) :
    D ≤ Q^a := by
  have h₀ := charge_log q hq hD h
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr ha
  rw [one_div,inv_mul_le_iff₀ hp,← Real.log_pow] at h₀
  have hQ := lt_of_lt_of_le (Nat.zero_lt_one) ((hq (Classical.arbitrary _)).1.trans
    (hq (Classical.arbitrary _)).2)
  have hm := (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))
    (pow_pos (Nat.cast_pos.mpr hQ) a)).mp h₀
  exact_mod_cast hm

#print axioms charge
end Cyclic.Orders.Joint.Rectify
end
