import OrdersOrderedFlagKernel

/-! The law used for a vertex is normalized at every point. Variation
is controlled by the change of the positive kernel alone, irrespective
of the cardinality of the label alphabet. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m k n r b a c : ℕ}

namespace Digit
open U3.Predict
open scoped Pointwise
variable [NeZero p] {γ : Fin k → ZMod p} {w : ZMod p → ℝ}
  {R V D : Finset (Sharp.Z m)} {E : Finset (ZMod p)} {v : Sharp.Z m}

theorem log_bound {a b L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ L) : |a-b| ≤ (a+b)*L := by
  have hl := (abs_nonneg _).trans h
  have hx := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hy := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at hx
  rw [Real.log_div hb.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha.le hl,mul_nonneg hb.le hl]

theorem variation (hw : Kernel γ b n w)
    (hr : R.Nonempty) (hv : v ∈ V) (u : ZMod p → Sharp.Z m)
    (x y : ZMod p) (δ : ℝ) (hd : 0 ≤ δ) (hb : Bohr γ δ (y-x)) :
    ∑ z ∈ V, |decideAt w R V v u y z - decideAt w R V v u x z| ≤
      2^(n+1)*δ := by
  have h (i : ZMod p) : |w (y-i) - w (x-i)| ≤ (w (y-i)+w (x-i))*(2^n*δ) := by
    apply log_bound (hw.pos _) (hw.pos _)
    have hh := hw.logLip hd (x-i) _ hb
    rwa [show x-i+(y-x)=y-i by abel] at hh
  simp only [decideAt,← expect_sub_distrib,← sub_mul]
  apply (sum_le_sum (fun z _ => abs_expect_le _ _)).trans
  simp only [abs_mul,abs_of_nonneg (chance_nn _ _ _ _ _),← expect_sum_comm,← mul_sum,
    chance_total hr hv,mul_one]
  apply (expect_le_expect (fun i _ => h i)).trans
  rw [← expect_mul,expect_add_distrib,mean_sub,mean_sub,hw.mean,pow_succ]
  exact le_of_eq (by ring)

theorem supported (h : v ∈ V) (R : Finset (Sharp.Z m)) (w : ZMod p → ℝ)
    (u : ZMod p → Sharp.Z m) (x : ZMod p) (z : Sharp.Z m) (hz : z ∉ V) :
    decideAt w R V v u x z = 0 := by
  have h₀ (a : Sharp.Z m) : guess V v a ≠ z := by
    have hm : guess V v a ∈ V := by unfold guess;split <;> assumption
    exact fun e => hz (e ▸ hm)
  simp [decideAt,chance,h₀]

theorem hit_mass (hw : ∀ t, 0 ≤ w t) (u : ZMod p → Sharp.Z m)
    (he : ∀ x y, x-y ∈ E-E → u x - u y ∈ R)
    (h : eps n ≤ 𝔼 t, if t ∈ E-E then w t else 0)
    (hcard : (D+R).card ≤ 2^b)
    {x : ZMod p} {z : Sharp.Z m} (hz : z ∈ V) (hd : z - u x ∈ D) :
    eps (n+b) ≤ decideAt w (D+R) V v u x z := by
  let f := fun t => if t ∈ E-E then w t else 0
  have h₁ : eps n ≤ Cube.len (D+R) * decideAt w (D+R) V v u x z := by
    change eps n ≤ 𝔼 t, f t at h
    rw [← mean_sub f x] at h
    apply h.trans
    rw [decideAt,mul_expect]
    apply expect_le_expect
    intro y _
    by_cases hy : x-y ∈ E-E
    · have hr : z - u y ∈ D+R := by
        rw [← sub_add_sub_cancel z (u x) (u y)]
        exact add_mem_add hd (he _ _ hy)
      rw [show f (x-y) = w (x-y) by simp [f,hy],mul_left_comm]
      exact le_mul_of_one_le_right (hw _) (chance_useful hz hr)
    · rw [show f (x-y) = 0 by simp [f,hy]]
      exact mul_nonneg (Cube.len_nonneg _) (mul_nonneg (hw _) (chance_nn _ _ _ _ _))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right ((GraphLift.len_card_iff _).mpr hcard)
    (decision_nn hw _ _ _ _ _ _))
  rw [eps,pow_add,← div_div,div_le_iff₀' (by positivity)]
  exact h₂

end Digit
end Cyclic.Orders.Flag
end
