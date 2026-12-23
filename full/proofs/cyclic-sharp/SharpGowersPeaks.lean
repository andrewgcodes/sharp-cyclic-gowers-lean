import SharpGowersOrthogonal
import SharpCoordSynth
import GowersGraph

/-! Averages of masked derivative correlations. Dropping the rows whose
fourth power is small costs at most half the original average. -/
noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
open scoped Classical
open Gowers (U delta)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_mono {m n : ℕ} (h : m ≤ n) : eps n ≤ eps m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem eps_half (n : ℕ) : eps (n+1) = eps n/2 := by rw [eps, eps, pow_succ,div_mul_eq_div_div]

theorem eps_pow (n r : ℕ) : eps n ^ r = eps (n*r) := by
  rw [eps, eps, div_pow, one_pow, pow_mul]

theorem eps_mul (n r : ℕ) : eps n * eps r = eps (n+r) := by
  rw [eps,eps,eps,pow_add,one_div_mul_one_div]

omit [Fintype H] in
theorem delta_unit {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h x : H) :
    ‖delta h f x‖ ≤ 1 := by
  rw [delta,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

omit [Fintype H] in
theorem delta_comm (h k : H) (f : H → ℂ) : delta h (delta k f) = delta k (delta h f) := by
  funext x
  simp only [delta, map_mul, Complex.conj_conj, add_right_comm x h k]
  ring

def score (F : H → Grid p d → ℂ) (A : H → Prop) (q : H → Z d) (z : Grid p d) : ℂ :=
  𝔼 a, mask A q z a * 𝔼 x, delta z (F a) x

omit [AddCommGroup H] in
theorem score_mean (F : H → Grid p d → ℂ) (A : H → Prop) (q : H → Z d) :
    (𝔼 z, score F A q z) = ↑(𝔼 a, if A a then ‖hat (F a) (q a)‖^2 else 0) := by
  unfold score
  rw [expect_comm, Complex.ofReal_expect]
  refine expect_congr rfl fun a _ => ?_
  by_cases ha : A a
  · simp only [mask, masked, if_pos ha, mul_comm (phase (q a) _)]
    exact delta_phase _ _
  · simp [mask, masked, ha]

omit [AddCommGroup H] in
theorem peaks [Nonempty H] {S : Finset (Z d)} (F : H → Grid p d → ℂ)
    (hF : ∀ a x, ‖F a x‖ ≤ 1) (hS : honest p (diff S))
    (hs : ∀ a, ∃ c, F a = synth p S c)
    (hu : eps n ≤ 𝔼 a, U 2 (F a)^4) :
    ∃ (A : H → Prop) (q : H → S),
      (∀ a, A a → eps (n+1) ≤ ‖hat (F a) (q a).val‖^2) ∧
      eps (n+1) ≤ ‖𝔼 z, score F A (fun a => (q a).val) z‖ := by
  have hn : S.Nonempty := by
    by_contra he
    have he' (a) : F a = fun _ => 0 := by
      obtain ⟨c,hc⟩ := hs a
      rw [hc,not_nonempty_iff_eq_empty.mp he]
      funext x; simp [synth]
    simp only [he',Gowers.U_zero,zero_pow (by decide : (4:ℕ) ≠ 0),expect_const_zero] at hu
    exact (eps_pos _).not_ge hu
  have ha (a) : ∃ k : S, U 2 (F a)^4 ≤ ‖hat (F a) k.val‖^2 := by
    obtain ⟨c,hc⟩ := hs a
    have hb : ∀ x, ‖synth p S c x‖ ≤ 1 := by rw [← hc]; exact hF a
    obtain ⟨k,hk,he⟩ := peak_synth hS hb hn
    exact ⟨⟨k,hk⟩, by rw [hc]; exact he⟩
  choose q hq using ha
  let A := fun a => eps (n+1) ≤ ‖hat (F a) (q a).val‖^2
  refine ⟨A,q,fun _ h => h,?_⟩
  rw [score_mean, Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have he (a : H) :
      U 2 (F a)^4 ≤ (if A a then ‖hat (F a) (q a).val‖^2 else 0) + eps (n+1) := by
    split
    · exact le_add_of_le_of_nonneg (hq a) (eps_pos _).le
    · next hh => rw [zero_add]; exact (hq a).trans (lt_of_not_ge hh).le
  have ht := hu.trans (expect_le_expect fun a _ => he a)
  rw [expect_add_distrib,Fintype.expect_const] at ht
  have hh := eps_half n
  linarith only [ht,hh]

theorem mean_power {α : Type} [Fintype α] [Nonempty α] (f : α → ℂ) {r : ℕ} (hr : 0 < r)
    (h : eps n ≤ ‖𝔼 i, f i‖) : eps (n*r) ≤ 𝔼 i, ‖f i‖^r := by
  rw [← eps_pow]
  exact (pow_le_pow_left₀ (eps_pos _).le (h.trans (RCLike.norm_expect_le (K := ℂ))) r).trans
    (Gowers.expect_power (fun i => ‖f i‖) (fun _ => norm_nonneg _) hr)

theorem popular_bound {F : H → ℝ} {A : H → Prop} {a b : ℝ} (hF : ∀ i, 0 ≤ F i)
    (ha : a ≤ Cube.pr A) (hb : ∀ i, A i → b ≤ F i) (hb0 : 0 ≤ b) :
    a*b ≤ 𝔼 i, F i := by
  apply le_trans (mul_le_mul_of_nonneg_right ha hb0)
  rw [Gowers.pr_expect,expect_mul]
  refine expect_le_expect fun i _ => ?_
  by_cases h : A i
  · rw [if_pos h,one_mul]; exact hb i h
  · rw [if_neg h,zero_mul]; exact hF i

#print axioms peaks
end Cyclic.Sharp.Select
