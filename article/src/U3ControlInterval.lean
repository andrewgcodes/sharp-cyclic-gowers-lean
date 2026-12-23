import U3Control
import U3ControlTaper
import IntervalU4Defs

/-!
# The normalized interval conclusion with the original period N

First use the cyclic bound on the zero extension at order 8N. For
large N the two ends are tapered before the explicit period change.
For small N, Fourier inversion already supplies a character.
-/
noncomputable section
namespace Cyclic.U3
open Finset Gowers
open scoped BigOperators
set_option autoImplicit false
namespace Period
variable {N D : ℕ} [NeZero N] {f g : ZMod N → ℂ} {τ : ℝ}

lemma mean_character (hg : ∀ x, ‖g x‖ ≤ 1) (hc : τ ≤ corr f g) :
    ∃ a : ZMod N, τ/N ≤ corr f (chi a) := by
  have h (x : ZMod N) : ‖f x * g x‖ ≤ ∑ a, ‖hat f a‖ := by
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (hg x)).trans
    rw [← inversion f x]
    exact norm_sum_le_of_le _ (fun a _ => by rw [norm_mul,norm_chi,mul_one])
  have hmean : τ ≤ ∑ a, ‖hat f a‖ :=
    hc.trans ((norm_avg h).trans_eq (Fintype.expect_const _))
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => ‖hat f a‖) univ_nonempty
  refine ⟨-a,(div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))).mpr ?_⟩
  apply (hmean.trans (sum_le_sum ha)).trans
  simp only [corr,chi_neg_left,hat,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm,le_refl]

lemma short_interval (hτ : 0 < τ) (hN : τ*N < 16)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hc : τ ≤ corr f g) :
    Target (2*D+1) (τ^2/256) f := by
  obtain ⟨a,ha⟩ := mean_character hg hc
  apply (normalize (Test.chi a) (by norm_num) (η := τ^2/256) (le_trans ?_ ha)).mono
    (by omega) le_rfl
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))]
  linarith [mul_le_mul_of_nonneg_left hN.le hτ.le]

lemma long_interval (hτ : 0 < τ) (ht : τ ≤ 1) (hN : 16 ≤ τ*N)
    (hf : ∀ x, ‖f x‖ ≤ 1) {d : ℕ} {F : H d → ℂ} (hF : H.Decoder 1 1 F) (u : H d)
    (hc : τ ≤ corr f (fun x => F (u.orbit x))) :
    Target (2*d+1) (τ^2/256) f := by
  have h := change_period (N := N) u hF zero_le_one (taper_window hτ)
  have he := taper_corr hτ hN hf (fun x => hF.1 (u.orbit x)) hc
  apply normalize h (by positivity)
  apply le_trans _ he
  field_simp
  nlinarith

lemma restrict_period (hτ : 0 < τ) (ht : τ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (h : Target D τ (Interval.extend f)) : Target (2*D+1) (τ^2/256) f := by
  obtain ⟨g,hg,hc⟩ := from_target h
  obtain ⟨d,hd,u,_,F,hF,he⟩ := hg
  have h' := hc.trans (Interval.extend_corr f g)
  have he' (x : ZMod N) : g (x.val : ZMod (8*N)) = F (u.orbit x) := by
    rw [← he,H.orbit,H.orbit,ZMod.val_natCast_of_lt (by have := x.val_lt; omega)]
  simp only [he'] at h'
  change τ ≤ corr f (fun x => F (u.orbit x)) at h'
  rcases lt_or_ge (τ*N) 16 with hN|hN
  · exact short_interval hτ hN (fun x => hF.1 (u.orbit x)) h'
  exact (long_interval hτ ht hN hf hF u h').mono (by omega) le_rfl

lemma interval_loss {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (C : ℕ) :
    (δ/2)^(8*C+8) ≤ ((δ/8/2)^C)^2/256 := by
  have hd : δ/2 ≤ (1:ℝ)/2 := by linarith
  have h1 := pow_le_pow_left₀ (by positivity) hd 8
  have h2 := pow_le_pow_left₀ (by positivity) (Interval.loss_bound hδ hu C) 2
  rw [← pow_mul,show 4*C*2 = 8*C by ring] at h2
  rw [pow_add]
  exact (mul_le_mul h2 h1 (by positivity) (by positivity)).trans_eq (by ring)

end Period

theorem interval_of_upper
    (h : ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 3 f →
        ∃ D : ℕ, (D:ℝ) ≤ C * Real.logb 2 (2/δ) ∧ Target D ((δ/2)^C) f) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U 3 f →
        ∃ D : ℕ, (D:ℝ) ≤ C * Real.logb 2 (2/δ) ∧ Target D ((δ/2)^C) f := by
  obtain ⟨C,_,hc⟩ := h
  refine ⟨8*C+8,by omega,?_⟩
  intro N _ δ hδ hu f hf h3
  obtain ⟨D,hD,ht⟩ := hc (8*N) (δ/8) (by positivity) (by linarith) _
    (Interval.extend_bound hf) (Interval.lower hδ h3)
  have hτ : (δ/8/2)^C ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  refine ⟨2*D+1,?_,(Period.restrict_period (by positivity) hτ hf ht).mono le_rfl
    (Period.interval_loss hδ hu C)⟩
  obtain ⟨h1,h2⟩ := Interval.log_bound hδ hu
  push_cast
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) C)]

theorem interval_of_prime (hprime : ∃ C : ℕ, Period.Prime C) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U 3 f →
        ∃ D : ℕ, (D:ℝ) ≤ C * Real.logb 2 (2/δ) ∧ Target D ((δ/2)^C) f :=
  interval_of_upper (upper_of_prime hprime)

#print axioms Period.restrict_period
#print axioms interval_of_upper
#print axioms interval_of_prime
end Cyclic.U3
