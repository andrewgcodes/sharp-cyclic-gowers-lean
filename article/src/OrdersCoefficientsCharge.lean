import OrdersDefs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Each prime contributes its maximal power, weighted by log p.
Only one detection event is required per prime. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω V : Type} [Fintype Ω] [AddCommGroup V] {D p m : ℕ}

def weight (D p : ℕ) := (D.factorization p : ℝ) * Real.log p

lemma log_eq (hD : D ≠ 0) : Real.log D = ∑ p ∈ D.primeFactors, weight D p := by
  have he : (D:ℝ) = ∏ p ∈ D.primeFactors, (p:ℝ)^D.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hD
  rw [he,Real.log_prod]
  · simp only [weight,Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)

lemma log_superset (hD : D ≠ 0) (hm : m ≠ 0) (hd : m ∣ D) :
    Real.log m = ∑ p ∈ D.primeFactors, weight m p := by
  rw [log_eq hm]
  refine sum_subset (Nat.primeFactors_mono hd hD) ?_
  intro p hp hn
  have hn' : ¬p ∣ m := fun h => hn (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hm⟩)
  simp [weight,Nat.factorization_eq_zero_of_not_dvd hn']

lemma full_power (hm : m ≠ 0) (hd : m ∣ D) (hp : p ∈ D.primeFactors)
    (hne : ¬m ∣ D / p) : m.factorization p = D.factorization p := by
  obtain ⟨hpp,hpd,hD⟩ := Nat.mem_primeFactors.mp hp
  have hle := (Nat.factorization_le_iff_dvd hm hD).mpr hd
  refine le_antisymm (hle p) (le_of_not_gt fun hlt => hne ?_)
  have hq := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hpd) hpp.pos
  apply (Nat.factorization_le_iff_dvd hm hq.ne').mp
  rw [Nat.factorization_div hpd,hpp.factorization]
  intro i
  rw [Finsupp.tsub_apply]
  by_cases he : i = p
  · subst i
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne he,Nat.sub_zero]
    exact hle i

lemma weight_nn (D : ℕ) (hp : p ∈ D.primeFactors) : 0 ≤ weight m p := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le
  exact mul_nonneg (by positivity) (Real.log_nonneg h1)

lemma avg_sum_finset {ι : Type} (ν : Law Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    ν.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ν.avg (f i) := by
  simp only [Law.avg,mul_sum]
  exact sum_comm

theorem lcm_log (ν : Law Ω) (q : Ω → V) {b α : ℝ}
    (hbits : ∀ x, 0 < ν.mass x → addOrderOf (q x) ≠ 0 ∧ Real.log (addOrderOf (q x)) ≤ b)
    (hpay : ∀ t : ℕ, (∃ x, 0 < ν.mass x ∧ t • q x ≠ 0) →
      α ≤ ν.probability (fun x => t • q x ≠ 0)) :
    ∃ D : ℕ, D ≠ 0 ∧ α * Real.log D ≤ b ∧ ∀ x, 0 < ν.mass x → D • q x = 0 := by
  let S := univ.filter (fun x => 0 < ν.mass x)
  let D := S.lcm (fun x => addOrderOf (q x))
  have hD : D ≠ 0 := lcm_ne_zero_iff.mpr fun x hx => (hbits x (mem_filter.mp hx).2).1
  have hd (x) (hx : 0 < ν.mass x) : addOrderOf (q x) ∣ D :=
    dvd_lcm (mem_filter.mpr ⟨mem_univ _,hx⟩)
  refine ⟨D,hD,?_,fun x hx => addOrderOf_dvd_iff_nsmul_eq_zero.mp (hd x hx)⟩
  let E := fun p x => (D / p) • q x ≠ 0
  have ha (p) (hp : p ∈ D.primeFactors) : α ≤ ν.probability (E p) := by
    apply hpay
    by_contra! hc
    have hh : D ∣ D / p := lcm_dvd fun x hx =>
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hc x (mem_filter.mp hx).2)
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hpos := Nat.pos_of_ne_zero hD
    exact (Nat.div_lt_self hpos hpp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos hpd) hpp.pos) hh)
  let f := fun p x => weight D p * @ite ℝ (E p x) (Classical.propDecidable _) 1 0
  calc
    _ = ∑ p ∈ D.primeFactors, α * weight D p := by rw [← mul_sum,← log_eq hD]
    _ ≤ ∑ p ∈ D.primeFactors, ν.avg (f p) := by
      apply sum_le_sum
      intro p hp
      unfold f
      rw [Law.avg_smul,mul_comm α]
      exact mul_le_mul_of_nonneg_left (ha p hp) (weight_nn D hp)
    _ = ν.avg (fun x => ∑ p ∈ D.primeFactors, f p x) := (avg_sum_finset ν _ f).symm
    _ ≤ b := by
      apply ν.avg_of_le
      intro x hx
      obtain ⟨hm,hb⟩ := hbits x hx
      apply le_trans _ hb
      rw [log_superset hD hm (hd x hx)]
      apply sum_le_sum
      intro p hp
      unfold f
      split
      · rename_i he
        have hh := full_power hm (hd x hx) hp (fun h => he (addOrderOf_dvd_iff_nsmul_eq_zero.mp h))
        rw [mul_one,weight,weight,hh]
      · rw [mul_zero]
        exact weight_nn D hp

#print axioms lcm_log
end Cyclic.Orders.Coefficients
end
