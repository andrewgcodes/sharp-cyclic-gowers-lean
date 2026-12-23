import ShortLiftWords
import ShortIndividualCover

/-! Apply the weighted compression theorem, then divide by the common
multiple. The representation is chosen as a function of the defect
value. Both signs are obtained by scaling the output list. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short.Lift
open Cube Counting Individual
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {n p e D j q : ℕ}

def Stable [Module ℚ V] (B : Balls V) : Prop :=
  ∀ r : ℚ, ∀ {t : ℕ} {x : V}, B.near t x → B.near t (r • x)

theorem Stable.doubles [Module ℚ V] {B : Balls V} (h : Stable B) : B.doubles := by
  intro t x hx
  simpa only [two_smul ℚ x] using h 2 hx

theorem power_two (hn : 2 ≤ n) : (2:ℝ) ≤ 2^n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega)

theorem compression_length (hn : 2 ≤ n) :
    (200000 * (180 * Real.log ((2:ℝ)^n) + (9:ℕ) + (↑(n^50) : ℝ)))^8000 ≤
      (↑(n^700000) : ℝ) := by
  have h2 := power_two hn
  have hlog := log_bound (by positivity : 0 < (2:ℝ)^n) le_rfl
  have hlog' : 0 ≤ Real.log ((2:ℝ)^n) := Real.log_nonneg (by linarith)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn50 : (n:ℝ) ≤ (n:ℝ)^50 := by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ n) (by decide : 1 ≤ 50)
  have he : (38000000:ℝ) ≤ (n:ℝ)^30 :=
    (by norm_num : (38000000:ℝ) ≤ 2^30).trans (pow_le_pow_left₀ (by norm_num) hn' _)
  push_cast
  calc
    _ ≤ ((n:ℝ)^80)^8000 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [show 80 = 30 + 50 by rfl, pow_add]
      apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ (n:ℝ)^50))
      linarith only [hlog,hn',hn50]
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by decide)

theorem signed_error (B : Balls V) (T : Finset V) (x : V) (h : B.spans T q x) :
    ∃ c : Fin T.card → ℤ, (∀ i, (c i).natAbs ≤ 1) ∧
      B.near q (x - ∑ i, c i • cols T i) := by
  obtain ⟨A,hA,C,hC,he⟩ := h
  refine ⟨fun i => flags T A i - flags T C i,?_,?_⟩
  · intro i
    dsimp only [flags]
    split_ifs <;> decide
  · simp only [sub_smul, Finset.sum_sub_distrib, flags_eval T A hA, flags_eval T C hC]
    exact he

variable [Module ℚ V]

theorem scale_error (B : Balls V) (hB : Stable B) (T : Finset V) (x : V)
    (hD : 0 < D) (h : B.spans T q (D • x)) (s : ℤ) :
    ∃ c : Fin T.card → ℤ, (∀ i, (c i).natAbs ≤ 1) ∧
      B.near q (s • x - ∑ i, c i • (((s : ℚ) * (D : ℚ)⁻¹) • cols T i)) := by
  obtain ⟨c,hc,he⟩ := signed_error B T _ h
  refine ⟨c,hc,?_⟩
  have hh := hB ((s : ℚ) * (D : ℚ)⁻¹) he
  rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ D, mul_smul,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hD.ne'), Int.cast_smul_eq_zsmul, smul_sum] at hh
  simp only [smul_comm ((s : ℚ) * (D : ℚ)⁻¹) (c _)] at hh
  exact hh

theorem compression [Fintype H] (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hlarge : 2^(n^50) < p) (hann : ∀ x : H, p^e • x = 0)
    (B : Balls V) (hB : Stable B) (F : H → V) (hF : covered B (fun _ => True) F ((2:ℝ)^n))
    (s : ℤ) :
    ∃ (g : H → V), Correction n F g ∧
      ∃ (d Q : ℕ) (P : Fin d → V) (c : V → Fin d → ℤ),
        d ≤ Q ∧ Q ≤ n^700000 ∧ (∀ i, Differences F 9 (P i)) ∧ (∀ x i, (c x i).natAbs ≤ 1) ∧
        ∀ a b, B.near (32*Q) (s • defect g a b - ∑ i, c (defect g a b) i • P i) := by
  obtain ⟨D,hD,hDj,hcard⟩ := choose_divisors hn
  obtain ⟨S,T,Q,_,hS,hQ,hT,ht,hf⟩ := weighted_compression B (fun _ => True) F _
    (power_two hn) (.inl hF) hB.doubles 9 (n^50) (by positivity)
  have hs : size H ≤ ((2:ℝ)^n)^360385 * num S := by
    have he : Real.exp (-(360385 * Real.log ((2:ℝ)^n))) = (((2:ℝ)^n)^360385)⁻¹ := by
      rw [Real.exp_neg, show (360385:ℝ) = (↑(360385:ℕ):ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log (by positivity)]
    rwa [he,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (num S)] at hS
  obtain ⟨g,hg,hw⟩ := correct F hp hann hD (hDj.trans hlarge) hDj hcard hs
  let P := fun i => ((s : ℚ) * (D : ℚ)⁻¹) • cols T i
  have hP (i) : Differences F 9 (P i) := by
    obtain ⟨a,b,c,hc,he,hv⟩ := ht (cols T i) (T.equivFin.symm i).property
    exact Weighted.differences (F := F) (S := S) (s := 9) (u := 0) (j := n^50)
      (x := cols T i) ⟨a,b,c,hc,he.symm,hv⟩ _
  have hh (x : V) : ∃ c : Fin T.card → ℤ, (∀ i, (c i).natAbs ≤ 1) ∧
      (x ∈ defects g → B.near (32*Q) (s • x - ∑ i, c i • P i)) := by
    by_cases h : x ∈ defects g
    · obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp h
      obtain ⟨c,hc,hc'⟩ := scale_error B hB T _ hD (hf _ (hw a b)) s
      exact ⟨c,hc,fun _ => hc'⟩
    · exact ⟨0,fun _ => by simp,fun h' => (h h').elim⟩
  choose c hc he using hh
  exact ⟨g,hg,T.card,Q,P,c,hT,Nat.cast_le (α := ℝ) |>.mp (hQ.trans (compression_length hn)),
    hP,hc,fun a b => he _ (defect_mem g a b)⟩

#print axioms compression

end Cyclic.Short.Lift
end
