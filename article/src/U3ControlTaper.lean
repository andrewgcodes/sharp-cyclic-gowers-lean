import U3ControlPeriod

/-! Tapering an interval test. The loss is bounded by the number of
sampled points in the two end pieces, including the roundoff at zero. -/
noncomputable section
namespace Cyclic.U3.Period
open Finset Gowers Control.Period
open scoped BigOperators
set_option autoImplicit false
variable {τ : ℝ} {N : ℕ} [NeZero N]

def taper (τ x : ℝ) := min 1 (min (16/τ*x) (16/τ*(1-x)))

lemma taper_window (hτ : 0 < τ) : Window (16/τ) (taper τ) := by
  have h {x : ℝ} (hx : x ∈ UnitI) : 0 ≤ taper τ x :=
    le_min zero_le_one (le_min (mul_nonneg (by positivity) hx.1)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)))
  refine ⟨⟨by positivity,fun {x} hx => ?_,fun {x y} _ _ => ?_,?_,?_⟩,fun {_} hx => h hx⟩
  · rw [Real.norm_of_nonneg (h hx)]
    exact min_le_left _ _
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,taper,taper]
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    refine max_le (by rw [sub_self,abs_zero];positivity) ?_
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [← mul_sub,← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_mul,
      abs_of_pos (by positivity : 0 < 16/τ),abs_sub_comm y x]
    exact max_le le_rfl le_rfl
  · simp [taper,show 0 ≤ 16/τ by positivity]
  simp [taper,show 0 ≤ 16/τ by positivity]

lemma taper_one (hτ : 0 < τ) {x : ℝ} (hx : τ/16 ≤ x) (hy : τ/16 ≤ 1-x) :
    taper τ x = 1 := by
  have h (a : ℝ) (ha : τ/16 ≤ a) : 1 ≤ 16/τ*a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hτ]
    linarith
  exact min_eq_left (le_min (h _ hx) (h _ hy))

lemma taper_grid (hτ : 0 < τ) (x : ZMod N) :
    1 - taper τ (x.val / (N:ℝ)) ≤
      (if x.val < ⌈τ/16*N⌉₊ then (1:ℝ) else 0) +
      (if N-x.val < ⌈τ/16*N⌉₊ then (1:ℝ) else 0) := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have h := clock_time x
  have h0 := (taper_window hτ).nonneg (s := (x.val:ℝ)/N) ⟨h.1,h.2.le⟩
  split_ifs with he hf
  · linarith
  · linarith
  · linarith
  rename_i hf
  have h1 := (Nat.le_ceil (τ/16*(N:ℝ))).trans (Nat.cast_le.mpr (not_lt.mp he))
  have h2 := (Nat.le_ceil (τ/16*(N:ℝ))).trans (Nat.cast_le.mpr (not_lt.mp hf))
  rw [Nat.cast_sub x.val_lt.le] at h2
  have ha : τ/16 ≤ (x.val:ℝ)/N := (le_div_iff₀ hn).mpr h1
  have hb : τ/16 ≤ 1-(x.val:ℝ)/N := by
    rw [le_sub_comm,div_le_iff₀ hn]
    linarith
  rw [taper_one hτ ha hb]
  simp

lemma end_sum (a : ZMod N → ℕ) (ha : Function.Injective a) (m : ℕ) :
    (∑ x, if a x < m then (1:ℝ) else 0) ≤ m := by
  rw [sum_boole]
  have h : (univ.filter fun x => a x < m).card ≤ (range m).card :=
    card_le_card_of_injOn a (fun _ hx => mem_range.mpr (mem_filter.mp hx).2) ha.injOn
  exact_mod_cast h.trans_eq (card_range m)

lemma taper_mean (hτ : 0 < τ) (hN : 16 ≤ τ*N) :
    (𝔼 x : ZMod N, (1 - taper τ (x.val / (N:ℝ)))) ≤ τ/2 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hi : Function.Injective (fun x : ZMod N => N-x.val) := by
    intro x y he
    apply ZMod.val_injective
    change N-x.val = N-y.val at he
    have := x.val_lt
    have := y.val_lt
    omega
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,div_le_iff₀ hn]
  apply (sum_le_sum (s := univ) (fun x _ => taper_grid hτ x)).trans
  rw [sum_add_distrib]
  apply (add_le_add (end_sum _ (ZMod.val_injective N) _) (end_sum _ hi _)).trans
  linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ τ/16*N)]

lemma norm_avg {f : ZMod N → ℂ} {g : ZMod N → ℝ} (h : ∀ x, ‖f x‖ ≤ g x) :
    ‖𝔼 x, f x‖ ≤ 𝔼 x, g x := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le_of_le _ (fun x _ => h x)) (by positivity)

lemma taper_corr {f g : ZMod N → ℂ} (hτ : 0 < τ) (hN : 16 ≤ τ*N)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hc : τ ≤ corr f g) :
    τ/2 ≤ corr f (fun x => (taper τ (x.val/(N:ℝ)) : ℂ)*g x) := by
  let v (x : ZMod N) := taper τ (x.val / (N:ℝ))
  have he (x : ZMod N) : ‖f x * g x - f x * (v x * g x)‖ ≤ 1 - v x := by
    have ht : v x ≤ 1 := min_le_left _ _
    have h : f x * g x - f x * (v x * g x) =
        ((1-v x:ℝ):ℂ) * (f x*g x) := by push_cast; ring
    rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht),norm_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht)
      (mul_le_one₀ (hf x) (norm_nonneg _) (hg x))
  have h := (norm_avg he).trans (taper_mean hτ hN)
  rw [expect_sub_distrib] at h
  have h' := norm_le_norm_sub_add (𝔼 x, f x * g x) (𝔼 x, f x * (v x * g x))
  change τ/2 ≤ ‖𝔼 x, f x * (v x * g x)‖
  unfold corr at hc
  linarith

#print axioms taper_window
#print axioms taper_mean
#print axioms taper_corr
end Cyclic.U3.Period
