import OrdersControlExactFourGuard

/-! Uniform control of the guarded scalar phase. The large integral
coefficients enter only through the lattice-preserving representation. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

open Control.Period (phase_norm)
variable {R δ : ℝ} {p : ℕ} {u : ZMod p → Vec r} {w : ZMod p → ℂ}

def signal (u : ZMod p → Vec r) (w : ZMod p → ℂ) (F : Vec r → ℝ) (a : ZMod p) :=
  w a * Gowers.e (F (u a))

lemma signal_unit (hs : Stable R u w) (F : Vec r → ℝ) (a : ZMod p) :
    ‖signal u w F a‖ ≤ 1 := by
  rw [signal,norm_mul,phase_norm,mul_one]
  exact hs.2.2.1 a

lemma distance_estimate (hR : 16 ≤ R) : R + 8*(1+R^6) ≤ R^8 := by
  have h₁ : 1 ≤ R := by linarith
  have h₂ := one_le_pow₀ h₁ (n := 6)
  have h₃ := le_self_pow₀ h₁ (by decide : 6 ≠ 0)
  have h₄ := mul_le_mul_of_nonneg_left (show (17:ℝ) ≤ R^2 by nlinarith)
    (by positivity : 0 ≤ R^6)
  rw [show R^8 = R^6*R^2 from pow_add R 6 2]
  linarith

namespace Action
variable {S : Shape r Y} {f : Op r Y} (h : Action S f)

variable [Fintype Y] [DecidableEq Y]

def Error (R : ℝ) (F : Vec r → ℝ) : Prop :=
  ∀ a b, ‖a‖ ≤ R → ‖b‖ ≤ R →
    |(F a - h.mat a last base) - (F b - h.mat b last base)| ≤ R^6 * ‖a-b‖

lemma aligned_estimate (hR : 16 ≤ R) (hs : Stable R u w)
    (F : Vec r → ℝ) (hF : h.Error R F) (a b : ZMod p)
    (hd : 0 ≤ δ) (c : Col r Y) (hc : c base = 1) (hi : ∀ i, Z (c i))
    (ha : ∀ i, |act S f (u b) c i - h.mat (u a) i base| ≤ δ) :
    ‖signal u w F a - signal u w F b‖ ≤ R^8*δ := by
  have hp : 1 ≤ R := by linarith
  by_cases hm : R^2*δ ≤ 1
  · obtain ⟨z,hz,hint,hclean⟩ := h.read_shift hc hi hd ha
    obtain ⟨hh,hcase⟩ := hs.2.2.2 a b z hint
    have hw := hh.trans (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hp))
    have hh' : ‖w a‖ * ‖Gowers.e (F (u a))-Gowers.e (F (u b))‖ ≤ 8*(1+R^6)*δ := by
      rcases hcase with he|he
      · have hv : ‖u b-u a‖ ≤ δ := he.symm ▸ hz
        obtain ⟨k,hk⟩ := h.read_phase hR (hs.2.1 _) (hs.2.1 _) hv hm hc hi ha (hclean he)
        have herror := (hF _ _ (hs.2.1 b) (hs.2.1 a)).trans
          (mul_le_mul_of_nonneg_left hv (by positivity))
        have ht : |F (u b)-F (u a)-k| ≤ (1+R^6)*δ := by
          rw [abs_le] at hk herror ⊢
          constructor <;> linarith
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hs.2.2.1 a)).trans (Gate.scalar_gap ht)
      · have hw' := he.trans (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hp))
        have hgap : ‖Gowers.e (F (u a))-Gowers.e (F (u b))‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [phase_norm,phase_norm];norm_num)
        refine (mul_le_mul hw' hgap (norm_nonneg _) (by positivity)).trans ?_
        have hx : R ≤ R^6 := le_self_pow₀ hp (by decide)
        nlinarith [mul_le_mul_of_nonneg_right hx hd]
    unfold signal
    rw [show w a * Gowers.e (F (u a)) - w b * Gowers.e (F (u b)) =
      (w a-w b) * Gowers.e (F (u b)) + w a * (Gowers.e (F (u a))-Gowers.e (F (u b))) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,phase_norm,mul_one,norm_sub_rev (w a)]
    exact (add_le_add hw hh').trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (distance_estimate hR) hd)
  have hfar : 2 * R^2 ≤ R^8 := by
    rw [show R^8 = R^6 * R^2 from pow_add R 6 2]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith : 2 ≤ R)
      (le_self_pow₀ hp (by decide))) (by positivity)
  exact (norm_sub_le_of_le (signal_unit hs F a) (signal_unit hs F b)).trans
    (by linarith [mul_le_mul_of_nonneg_right hfar hd])

#print axioms aligned_estimate
end Action
end Primitive
end Cyclic.Orders.NearFour.Exact
end
