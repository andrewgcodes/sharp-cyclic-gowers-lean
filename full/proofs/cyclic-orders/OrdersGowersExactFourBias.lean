import OrdersGowersExactFourTone

/-! The initial comparison for measured frequencies. Every untracked
frequency has a nonnegative contribution up to the same small error,
independently of the size of the real coefficients. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Test
variable {p m r n j L : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {w : ZMod p → ℝ}

lemma bias_eq (γ : Fin m → ZMod p) (w f : ZMod p → ℝ)
    (h : Index p) (V : Vec m → ℝ) :
    bias γ w f h V = ∑ ξ, freqMass f ![h.1,h.2] ξ * (tone γ w V ξ).re := by
  unfold bias tone
  simp only [autocorrR_cast,autocorr_expansion,sum_mul,mul_sum,expect_sum_comm,Complex.re_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [← Complex.re_ofReal_mul,mul_expect]
  congr 1
  apply expect_congr rfl
  intro y _
  unfold freqMass Gowers.spectrum
  ring

lemma tone_lower (hw : Kernel (Fin.append γ χ) n L w)
    (hm : m ≤ 2^j) (hn : 2*j+6 ≤ n) (V : Form m) (ξ : ZMod p) :
    (if Tracks γ χ (2^j) V ξ then (1:ℝ) else 0) - eps j ≤ (tone γ w V ξ).re := by
  split
  next hv =>
    have h := tone_error hw hv hn ξ
    rw [sub_self] at h
    have h₀ (y : ZMod p) : chi 0 y = 1 := by simp [chi]
    simp only [h₀,mul_one,← Complex.ofReal_expect,hw.mean,Complex.ofReal_one] at h
    have hh := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re,Complex.one_re,abs_le] at hh
    linarith
  next =>
    have h := tone_error hw (rounded V hm) hn ξ
    obtain ⟨a,ha,hξ⟩ := hw.fourier (ξ-index γ V)
    rw [hξ] at h
    have hh := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hh
    linarith

lemma mass_eq (f : ZMod p → ℝ) (h : Index p) (P : ZMod p → Prop) :
    mass f h P = ∑ ξ, freqMass f ![h.1,h.2] ξ * (if P ξ then 1 else 0) := by
  simp [mass,mul_ite]

end Test
open Test

theorem kernel_lower {p m r n L j : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {w : ZMod p → ℝ}
    (hw : Kernel (Fin.append γ χ) n L w) (hf : Glue.unit f)
    (hm : m ≤ 2^j) (hn : 2*j+6 ≤ n) (h : ZMod p × ZMod p) (V : Vec m →ₗ[ℝ] ℝ) :
    mass f h (Tracks γ χ (2^j) V) - eps j ≤ bias γ w f h V := by
  have he := sum_le_sum (s := univ) fun ξ _ =>
    mul_le_mul_of_nonneg_left (tone_lower hw hm hn V ξ) (Glue.mass_nn f ![h.1,h.2] ξ)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at he
  rw [bias_eq,mass_eq]
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_left (eps_pos j).le
    (freqMass_bound hf ![h.1,h.2])) _) he

#print axioms kernel_lower
end Cyclic.Orders.NearFour.Exact
end
