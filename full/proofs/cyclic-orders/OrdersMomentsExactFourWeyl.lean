import OrdersMomentsExactFourReciprocal
import OrdersApexExactFourWeyl
import OrdersFibreExactFour

/-! With the offset already frozen by the row test, the Weyl estimate
forces a large weighted fibre of the kernel's Fourier support. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
open scoped ComplexConjugate
namespace Skew

variable {p d r q L : ℕ} [NeZero p] {w : ZMod p → ℝ} {U : Fin d → ZMod p}
  {A : Fin r → ZMod p} {b : Fin r → ℤ}

def response (A : Fin r → ZMod p) (b : Fin r → ℤ) (w : ZMod p → ℝ) (t s : ZMod p) :=
  𝔼 z, (w z:ℂ) * comm A b t s z

def hot (U : Fin d → ZMod p) (L : ℕ) (M : ZMod p → ZMod p) (s : ZMod p) :=
  fun t => InBox U L (M t - M s)

def mask (U : Fin d → ZMod p) (L : ℕ) (M : ZMod p → ZMod p)
    (w : ZMod p → ℝ) (s t : ZMod p) :=
  if hot U L M s t then w t else 0

def leak (U : Fin d → ZMod p) (q : ℕ) (w : ZMod p → ℝ) (s : ZMod p) :=
  if Bohr U (eps q) s then 0 else w s

lemma response_le_one (hw : Kernel U q L w) (t s : ZMod p) :
    ‖response A b w t s‖ ≤ 1 := by
  unfold response
  refine (RCLike.norm_expect_le (K := ℂ)).trans (le_trans ?_ hw.mean.le)
  exact expect_le_expect fun z _ => by
    rw [norm_mul,comm_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos z)]

lemma response_small (hu : Contains U A b) (hw : Kernel U q L w) {t s : ZMod p}
    (ht : Bohr U (eps q) t) (hs : Bohr U (eps q) s)
    (hout : ¬ hot U L (skew A b) s t) :
    ‖response A b w t s‖ ≤ 16*((r+1:ℝ)*eps q) := by
  let ξ := skew A b t - skew A b s
  have he : (𝔼 z, (w z : ℂ) * chi ξ z) = 0 :=
    by_contra fun h => hout (hw.support _ h)
  unfold response
  rw [← sub_zero (𝔼 z, (w z:ℂ) * comm A b t s z),← he,← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  have h₁ (z) : ‖(w z:ℂ)*comm A b t s z - (w z:ℂ)*chi ξ z‖ ≤
      w z * (16*((r+1:ℝ)*eps q)) := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw.pos z)]
    exact mul_le_mul_of_nonneg_left (comm_estimate hu (.inr ht) (.inr hs)) (hw.pos z).le
  exact (expect_le_expect (fun z _ => h₁ z)).trans_eq (by rw [← expect_mul,hw.mean,one_mul])

lemma response_point (hu : Contains U A b) (hw : Kernel U q L w) (t s : ZMod p) :
    w t * w s * ‖response A b w t s‖ ≤
      mask U L (skew A b) w s t * w s + leak U q w t * w s + w t * leak U q w s +
        w t * w s * (16*((r+1:ℝ)*eps q)) := by
  have hp := hw.pos t
  have hp' := hw.pos s
  have h₀ : 0 ≤ eps q := by unfold eps; positivity
  have hbound := (mul_le_mul_of_nonneg_left (response_le_one (A := A) (b := b) hw t s)
    (mul_nonneg hp.le hp'.le)).trans_eq (mul_one _)
  have hlast : 0 ≤ w t * w s * (16*((r+1:ℝ)*eps q)) := by positivity
  have hmask : 0 ≤ mask U L (skew A b) w s t * w s := by
    unfold mask; split <;> positivity
  have hs₀ : 0 ≤ w t * leak U q w s := by unfold leak; split <;> positivity
  by_cases ht : Bohr U (eps q) t
  · rw [leak,if_pos ht,zero_mul,add_zero]
    by_cases hs : Bohr U (eps q) s
    · rw [leak,if_pos hs,mul_zero,add_zero]
      by_cases hz : hot U L (skew A b) s t
      · rw [mask,if_pos hz]
        exact hbound.trans (le_add_of_nonneg_right hlast)
      · exact (mul_le_mul_of_nonneg_left (response_small hu hw ht hs hz)
          (mul_nonneg hp.le hp'.le)).trans (le_add_of_nonneg_left hmask)
    · rw [leak,if_neg hs]
      exact hbound.trans ((le_add_of_nonneg_left hmask).trans (le_add_of_nonneg_right hlast))
  · rw [leak,if_neg ht]
    exact hbound.trans (((le_add_of_nonneg_left hmask).trans
      (le_add_of_nonneg_right hs₀)).trans (le_add_of_nonneg_right hlast))

theorem anchor (hu : Contains U A b) (hw : Kernel U q L w) {κ β : ℝ}
    (hβ : β + 2*eps q + 16*((r+1:ℝ)*eps q) ≤ κ^4)
    (h : κ^4 ≤ 𝔼 t, 𝔼 s, w t*w s*‖response A b w t s‖) :
    ∃ s, β ≤ 𝔼 t, mask U L (skew A b) w s t := by
  let m := fun s => 𝔼 t, mask U L (skew A b) w s t
  obtain ⟨s,_,hs⟩ := univ.exists_max_image m univ_nonempty
  have hm : (𝔼 t, 𝔼 z, mask U L (skew A b) w z t * w z) ≤ m s := by
    rw [expect_comm]
    simp only [← expect_mul]
    have h₁ := expect_le_expect (s := univ) (fun z _ =>
      mul_le_mul_of_nonneg_right (hs z (mem_univ z)) (hw.pos z).le)
    simpa only [← mul_expect,hw.mean,mul_one,m] using h₁
  have h₁ := h.trans (expect_le_expect fun t _ => expect_le_expect fun z _ =>
    response_point hu hw t z)
  simp only [expect_add_distrib,← expect_mul,← mul_expect,hw.mean,one_mul,mul_one] at h₁
  have hl : (𝔼 t, leak U q w t) ≤ eps q := hw.leakage
  exact ⟨s,by change β ≤ m s; linarith only [h₁,hβ,hl,hm]⟩

end Skew
#print axioms Skew.anchor
end Cyclic.Orders.NearFour.Exact
end
