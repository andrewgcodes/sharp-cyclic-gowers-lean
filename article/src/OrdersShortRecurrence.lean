import OrdersPartnersEvents

/-! One large entry of a fixed nondegenerate relation forces a second
large entry. The two-event entropy estimate then gives a tail
recurrence for each individual slot. -/
noncomputable section
namespace Cyclic.Orders.Scalar
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {Ω H : Type} [Fintype Ω] [Fintype H] {m : ℕ} {α : ℝ}
    {ν : Law Ω} {X : Fin m → Ω → H}

def tail (ν : Law Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  ν.probability (fun x => t < |Y x|)

lemma tail_nn (ν : Law Ω) (Y : Ω → ℝ) (t : ℝ) : 0 ≤ tail ν Y t :=
  ν.le_avg fun _ _ => by split <;> norm_num

lemma chebyshev (ν : Law Ω) (Y : Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t^2 * tail ν Y t ≤ ν.avg (fun x => Y x ^ 2) := by
  rw [tail,Law.probability,← Law.avg_smul]
  apply ν.avg_mono
  intro x _
  split
  next h => rw [mul_one,← sq_abs (Y x)]; exact pow_le_pow_left₀ ht h.le _
  next => rw [mul_zero]; exact sq_nonneg _

lemma force_second (c : Fin m → ℚ) (hc : ∀ i, c i ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Fin m → ℝ, (∑ i, (c i:ℝ) * z i) = 0 →
      ∀ u : ℝ, 0 ≤ u → ∀ i, C*u < |z i| → ∃ j, i ≠ j ∧ u < |z j| := by
  let a := fun i => |(c i:ℝ)|
  let A := ∑ i, a i
  have hp (i) : 0 < a i := abs_pos.mpr (by exact_mod_cast hc i)
  have hA : 0 ≤ A := sum_nonneg fun i _ => (hp i).le
  let C := 1 + ∑ i, A / a i
  have hC : 1 ≤ C := le_add_of_nonneg_right
    (sum_nonneg fun i _ => div_nonneg hA (hp i).le)
  refine ⟨C,hC,?_⟩
  intro z h u hu i hi
  by_contra! hn
  have h₁ : A / a i ≤ C := (single_le_sum (f := fun j => A / a j)
    (fun j _ => div_nonneg hA (hp j).le) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : A*u < a i * |z i| := by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hi (hp i))
    rw [← mul_assoc,mul_comm (a i)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp i)).mp h₁) hu
  have he := (sum_erase_add univ (fun j => (c j:ℝ)*z j) (mem_univ i)).trans h
  have he' : (c i:ℝ)*z i = -∑ j ∈ univ.erase i, (c j:ℝ)*z j := eq_neg_of_add_eq_zero_right he
  apply h₂.not_ge
  change |(c i:ℝ)| * |z i| ≤ _
  rw [← abs_mul,he',abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ univ.erase i, a j * u := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hn j (mem_erase.mp hj).1.symm) (hp j).le
    _ ≤ ∑ j, a j * u := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (hp j).le hu)
    _ = A*u := by rw [← sum_mul]

lemma union_bound (ν : Law Ω) (A : Ω → Prop) (B : Fin m → Ω → Prop)
    (h : ∀ x, 0 < ν.mass x → A x → ∃ j, B j x) :
    ν.probability A ≤ ∑ j, ν.probability (B j) := by
  unfold Law.probability
  rw [← ν.avg_sum (fun x j => if B j x then 1 else 0)]
  apply ν.avg_mono
  intro x hx
  have hn (j : Fin m) (_ : j ∈ (univ : Finset (Fin m))) :
      0 ≤ (if B j x then (1:ℝ) else 0) := by split <;> norm_num
  split
  next ha =>
    obtain ⟨j,hj⟩ := h x hx ha
    exact (if_pos hj).symm.le.trans (single_le_sum hn (mem_univ j))
  next => exact sum_nonneg hn

theorem recurrence (h : Contract ν X α) (ha : 0 ≤ α) (Z : Fin m → H → ℝ)
    {u v s : ℝ} (i : Fin m)
    (hforce : ∀ x, 0 < ν.mass x → v < |Z i (X i x)| →
      ∃ j, i ≠ j ∧ u < |Z j (X j x)|)
    (hsmall : ∀ j, tail ν (fun x => Z j (X j x)) u ≤ Real.exp (-s)) :
    let p := tail ν (fun x => Z i (X i x)) v
    p ≤ (m:ℝ) * (p * Real.exp (-s))^α := by
  intro p
  let A := fun x => v < |Z i (X i x)|
  let B := fun j x => A x ∧ i ≠ j ∧ u < |Z j (X j x)|
  have hi : 0 ≤ p := tail_nn ν _ _
  have hu := union_bound ν A B (by
    intro x hx hv
    obtain ⟨j,hj,ht⟩ := hforce x hx hv
    exact ⟨j,hv,hj,ht⟩)
  refine hu.trans ?_
  refine le_trans (sum_le_sum (g := fun _ => (p * Real.exp (-s))^α) ?_) (by simp)
  intro j _
  by_cases hij : i = j
  · have hz : ν.probability (B j) = 0 := by simp [Law.probability,B,hij]
    rw [hz]
    exact Real.rpow_nonneg (mul_nonneg hi (Real.exp_pos _).le) _
  · have he := h.pair_event ha hij (fun y => v < |Z i y|) (fun y => u < |Z j y|)
    refine (ν.probability_mono (fun _ hB => ⟨hB.1,hB.2.2⟩)).trans (he.trans ?_)
    exact Real.rpow_le_rpow (mul_nonneg hi (tail_nn ν _ _))
      (mul_le_mul_of_nonneg_left (hsmall j) hi) ha

lemma solve_recurrence (hm : 2 ≤ m) (hb : α < 1) {p s t : ℝ}
    (h : p ≤ (m:ℝ) * (p * Real.exp (-s))^α)
    (hgap : Real.log m + (1-α)*t ≤ α*s) : p ≤ Real.exp (-t) := by
  by_cases hp : 0 < p
  · have h₀ : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hh := Real.log_le_log hp h
    rw [Real.log_mul h₀.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity),Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
    apply (Real.log_le_iff_le_exp hp).mp
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    linarith
  exact (le_of_not_gt hp).trans (Real.exp_pos _).le

#print axioms force_second
#print axioms recurrence
#print axioms solve_recurrence
end Cyclic.Orders.Scalar
end
