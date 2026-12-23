import OrdersShortNearMaximum
import OrdersPartnersNear

/-! One comparison decreases the tail parameter from t to θt+a.
For all sufficiently large t the new parameter is at most t-1, so
induction on an integer upper bound suffices. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ} {ε : ℝ} {Ω H : Type} [Fintype Ω] [Fintype H]
open Scale

lemma tail_step {ν : Law Ω} {X : Word d → Ω → H} {Z : Word d → H → ℝ}
    (h : Star ν X) (hw : Wide k d)
    (hl : ∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x)))
    {u v t : ℝ} (hu : 0 ≤ u) (hv : factor k d * u ≤ v)
    (hh : tail ν X Z u ≤ Real.exp (-(slope k d*t + error k))) :
    tail ν X Z v ≤ Real.exp (-t) := by
  by_contra! hbad
  have hp := (Real.exp_pos _).trans hbad
  have hb := factor_pos k d
  obtain ⟨hq,heq⟩ := step h hw hl hb (factor_sq _ _).ge
    ((mul_nonneg hb.le hu).trans hv) hp
  have hv' := (tail_mono ν X Z ((le_div_iff₀' hb).mpr hv)).trans hh
  have hlow := (Real.log_le_iff_le_exp hq).mpr hv'
  have hhigh := (Real.lt_log_iff_exp_lt hp).mpr hbad
  change -Real.log (tail ν X Z (v/factor k d)) ≤
    slope k d * (-Real.log (tail ν X Z v)) + error k at heq
  linarith only [hlow,heq,mul_lt_mul_of_pos_left hhigh (slope_pos k d)]

theorem tail_scale (k d : ℕ) (hε : 0 < ε)
    (hr : 1 ≤ ratio k d) (hb : factor k d ≤ ratio k d ^ exponent k ε) :
    ∃ A : ℕ, 1 ≤ A ∧ (Wide k d →
      ∀ {Ω H : Type} [Fintype Ω] [Fintype H] (ν : Law Ω)
      (X : Word d → Ω → H) (Z : Word d → H → ℝ), Star ν X →
      (𝔼 w, ν.avg (fun x => Z w (X w x)^2)) ≤ 1 →
      (∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x))) →
      ∀ t : ℝ, 0 ≤ t → tail ν X Z ((A:ℝ)*(1+t)^(exponent k ε)) ≤ Real.exp (-t)) := by
  obtain ⟨T,_,hT⟩ := envelope_step k d hr hb hε
  obtain ⟨A,hA,hbase⟩ := initial d (T := T) (exponent_pos k hε)
  refine ⟨A,hA,?_⟩
  intro hw Ω H _ _ ν X Z h hs hl
  let R := fun t : ℝ => (A:ℝ)*(1+t)^(exponent k ε)
  have h₂ := maximum_second ν X Z hs
  have base (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ T) : tail ν X Z (R t) ≤ Real.exp (-t) := by
    rw [tail_maximum]
    exact hbase ν _ h₂ t ht hle
  have main (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ n → tail ν X Z (R t) ≤ Real.exp (-t) := by
    induction n with
    | zero =>
      intro t ht h₀
      rw [Nat.cast_zero] at h₀
      rw [show t = 0 by linarith only [ht,h₀],neg_zero,Real.exp_zero]
      exact ν.probability_le_one _
    | succ n ih =>
      intro t ht hn
      rcases le_or_gt t T with hle|hgt
      · exact base t ht hle
      let s := slope k d*t + error k
      obtain ⟨hs₀,hs₁,hscale⟩ := hT t hgt
      have hsn : s ≤ n := by unfold s; push_cast at hn; linarith only [hs₁,hn]
      have hu : 0 ≤ R s := by
        unfold R
        exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (add_nonneg zero_le_one hs₀) _)
      refine tail_step h hw hl hu ?_ (ih s hs₀ hsn)
      unfold R
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)
  exact fun t ht => main ⌈t⌉₊ t ht (Nat.le_ceil t)

#print axioms tail_step
#print axioms tail_scale
end Cyclic.Orders.Near
end
