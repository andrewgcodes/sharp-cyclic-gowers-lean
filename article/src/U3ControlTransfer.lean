import U3ControlFinite
import U3ControlNormalize
import U3ControlPeriod

/-! Complete blocks, translated cutoff, and normalization at the dyadic scale. -/
noncomputable section
namespace Cyclic.U3.Period
open Gowers
set_option autoImplicit false
variable {N p D n C : ℕ} [NeZero N] [NeZero p] {δ L : ℝ}

theorem pull {g : ZMod p → ℂ} (hg : Test D L g) (hL : 1 ≤ L) (t : ZMod N) (m : ℕ) :
    Test (2*D+1) (128*L) (pullTest t m g) := by
  obtain ⟨d,hd,u,hu,F,hF,he⟩ := hg
  obtain ⟨v,_,hv⟩ := H.offset (u^(N*m)) u hu
  obtain ⟨F',hF',hv'⟩ := hv hF (zero_le_one.trans hL)
  obtain ⟨d',hd',w,hw,W,hW,hw'⟩ :=
    change_period (N := N) v hF' (by positivity) circle_window
  obtain ⟨z,Z,hz,hZ,he'⟩ := H.translate hW (by positivity) hw t
  refine ⟨d',by omega,z,hz,Z,hZ.mono le_rfl (by linarith),fun x => ?_⟩
  simp only [he',hw']
  rw [H.orbit,hv',← pow_add,Nat.add_comm (N*m),pullTest,atBlock,← he,
    hF.eq (hu.natCast _)]
  rfl

def Prime (C : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
    ∀ f : ZMod p → ℂ, (∀ x, ‖f x‖ ≤ 1) → 1/(2:ℝ)^n ≤ U 3 f →
      ∃ B, Test (C*n) ((2:ℝ)^(C*n)) B ∧ 1/(2:ℝ)^(C*n) ≤ corr f B

lemma transfer (hprime : Prime C) (hn : 2 ≤ n) (hd : 1/(2:ℝ)^n ≤ δ/2048)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U 3 f) :
    ∃ g, Test (2*(C*n)+1) (128*(2:ℝ)^(C*n)) g ∧
      1/(2:ℝ)^(n*(C+1)) ≤ corr f g := by
  by_cases hN : 16 ≤ N
  · obtain ⟨P,hP⟩ := hprime n hn
    obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max P (8*N))
    let _ : NeZero p := ⟨hq.ne_zero⟩
    obtain ⟨h1,h8⟩ := max_le_iff.mp hp
    obtain ⟨t,ht,hl⟩ := localize_pad hN h8 hf
    have hm := hd.trans ((div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2048)).trans hl)
    obtain ⟨g,hg,hcorr⟩ := hP p hq h1 _ ht hm
    obtain ⟨m,hm'⟩ := padding_extract h8 (localize f t) g
    refine ⟨_,pull hg (one_le_pow₀ (by norm_num)) t m.val,?_⟩
    rw [pullTest_corr]
    have he : C*n ≤ n*(C+1) := by rw [Nat.mul_comm C,Nat.mul_add]; omega
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) he)).trans (hcorr.trans hm')
  obtain ⟨a,ha⟩ := small hu (by omega)
  have he : n ≤ n*(C+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have hb := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := C*n)
  refine ⟨_,(Test.chi a).mono (by omega) (by linarith),?_⟩
  have hδ : 0 ≤ δ := by linarith [show 0 < 1/(2:ℝ)^n by positivity]
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)).trans
    (hd.trans ((by linarith : δ/2048 ≤ δ/16).trans ha))

lemma norm_loss (hn : 2 ≤ n) (C : ℕ) :
    (1/(2:ℝ)^(n*(2*C+9))) * (1+128*2^(C*n)) ≤ 1/2^(n*(C+1)) := by
  have hb := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := C*n)
  have h : 1+128*(2:ℝ)^(C*n) ≤ 2^(8+C*n) := by
    rw [pow_add]
    linarith
  rw [one_div,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^(n*(C+1)))).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

lemma dyadic (hprime : Prime C) (hn : 2 ≤ n) (hd : 1/(2:ℝ)^n ≤ δ/2048)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U 3 f) :
    Target (2*(C*n)+1) (1/(2:ℝ)^(n*(2*C+9))) f := by
  obtain ⟨g,hg,he⟩ := transfer hprime hn hd hf hu
  exact normalize hg (by positivity) ((norm_loss hn C).trans he)

#print axioms pull
#print axioms transfer
#print axioms dyadic
end Cyclic.U3.Period
