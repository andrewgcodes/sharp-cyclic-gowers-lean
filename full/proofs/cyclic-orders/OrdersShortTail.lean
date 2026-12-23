import OrdersShortRecurrence

/-! Iterate the recurrence on the real exponential parameter. At large
parameters, replacing t by t/(2α) pays for the number of slots and
decreases t by at least one. A fixed polynomial threshold absorbs the
coefficient ratios at each such step. -/
noncomputable section
namespace Cyclic.Orders.Scalar
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

lemma scales (m : ℕ) (ha : 1/2 < α) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (b : ℕ) (T : ℝ), 1 ≤ b ∧ 1 ≤ T ∧
      ∀ t : ℝ, T < t → ∃ s : ℝ, 0 ≤ s ∧ s+1 ≤ t ∧
        Real.log m + (1-α)*t ≤ α*s ∧ C * (1+s)^b ≤ (1+t)^b := by
  let γ := (1/2:ℝ) / α
  have hp : 0 < α := by linarith
  have hg : 0 < γ := by unfold γ; positivity
  have hl : γ < 1 := (div_lt_one hp).mpr ha
  have he : α*γ = 1/2 := mul_div_cancel₀ _ hp.ne'
  have h₀ : 1 < 2 / (1+γ) := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt C h₀
  let T := max 1 (max (1 / (1-γ)) (Real.log m / (α-1/2)))
  have hb' : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega,pow_zero] at hb
    exact hb.not_ge hC
  refine ⟨b,T,hb',le_max_left _ _,?_⟩
  intro t ht
  have h₁ := le_of_max_le_left ht.le
  have h₂ := le_of_max_le_right ht.le
  have h₃ := (div_le_iff₀ (sub_pos.mpr hl)).mp (le_of_max_le_left h₂)
  have h₄ := (div_le_iff₀ (sub_pos.mpr ha)).mp (le_of_max_le_right h₂)
  have h₅ : 0 ≤ t := by linarith only [h₁]
  refine ⟨γ*t,mul_nonneg hg.le h₅,by linarith only [h₃],?_,?_⟩
  · rw [← mul_assoc,he]
    linarith only [h₄]
  have hr : 2/(1+γ) * (1+γ*t) ≤ 1+t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hl.le)]
  refine (mul_le_mul_of_nonneg_right hb.le (by positivity : 0 ≤ (1+γ*t)^b)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hr _

lemma start_tail (ν : Law Ω) (Y : Ω → ℝ) (m b : ℕ)
    (hY : ν.avg (fun x => (Y x)^2) ≤ (m:ℝ)) {T t B : ℝ}
    (hB : 1 ≤ B) (hbig : (m:ℝ) * Real.exp T ≤ B) (ht : 0 ≤ t) (hle : t ≤ T) :
    tail ν Y (B*(1+t)^b) ≤ Real.exp (-t) := by
  let u := B*(1+t)^b
  have hu : B ≤ u := le_mul_of_one_le_right (by linarith : 0 ≤ B)
    (one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+t))
  have hp : 0 < u := by linarith
  have hm : (m:ℝ) * Real.exp t ≤ u^2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg _)).trans
      (hbig.trans (hu.trans (le_self_pow₀ (hB.trans hu) (by decide))))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < u^2)
  refine ((chebyshev ν Y hp.le).trans hY).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact hm

theorem tails (hm : 2 ≤ m) (c : Fin m → ℚ) (hc : ∀ i, c i ≠ 0)
    (ha : 1/2 < α) (hb : α < 1) :
    ∃ B b : ℕ, 1 ≤ B ∧ 1 ≤ b ∧ ∀ {Ω H : Type} [Fintype Ω] [Fintype H]
      (ν : Law Ω) (X : Fin m → Ω → H) (Z : Fin m → H → ℝ),
      Contract ν X α → (∑ i, ν.avg (fun ω => Z i (X i ω)^2)) ≤ (m:ℝ) →
      (∀ ω, 0 < ν.mass ω → ∑ i, (c i:ℝ) * Z i (X i ω) = 0) →
      ∀ t : ℝ, 0 ≤ t → ∀ i, tail ν (fun ω => Z i (X i ω)) ((B:ℝ)*(1+t)^b) ≤ Real.exp (-t) := by
  obtain ⟨C,hC,hforce⟩ := force_second c hc
  obtain ⟨b,T,hb',hT,H⟩ := scales m ha hC
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 ((m:ℝ) * Real.exp T))
  have h₁ := le_of_max_le_left hB.le
  have h₂ := le_of_max_le_right hB.le
  refine ⟨B,b,by exact_mod_cast h₁,hb',?_⟩
  intro Ω A _ _ ν X Z h hsum hz
  have hi (i : Fin m) : ν.avg (fun ω => Z i (X i ω)^2) ≤ (m:ℝ) :=
    (single_le_sum (f := fun j => ν.avg (fun ω => Z j (X j ω)^2))
      (fun _ _ => ν.le_avg fun _ _ => sq_nonneg _) (mem_univ i)).trans hsum
  let R := fun t : ℝ => (B:ℝ)*(1+t)^b
  have base (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ T) (i : Fin m) :
      tail ν (fun ω => Z i (X i ω)) (R t) ≤ Real.exp (-t) :=
    start_tail ν _ m b (hi i) h₁ h₂ ht hle
  have main (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ n → ∀ i : Fin m,
      tail ν (fun ω => Z i (X i ω)) (R t) ≤ Real.exp (-t) := by
    induction n with
    | zero =>
      intro t ht hn
      exact base t ht (by rw [Nat.cast_zero] at hn; linarith only [hn,hT])
    | succ n ih =>
      intro t ht hn i
      rcases le_or_gt t T with hl|hl
      · exact base t ht hl i
      obtain ⟨s,hs,hs',hgap,hscale⟩ := H t hl
      have hst : s ≤ n := by push_cast at hn; linarith only [hs',hn]
      have hr : C * R s ≤ R t := by
        unfold R
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
      refine solve_recurrence hm hb (recurrence h (by linarith : 0 ≤ α) Z i ?_ (ih s hs hst)) hgap
      intro ω hω hw
      exact hforce (fun j => Z j (X j ω)) (hz ω hω) (R s)
        (by unfold R; positivity) i (hr.trans_lt hw)
  exact fun t ht => main ⌈t⌉₊ t ht (Nat.le_ceil _)

#print axioms scales
#print axioms tails
end Cyclic.Orders.Scalar
end
