import OrdersMomentsNearFour
import OrdersFibreNearFour
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The concrete finite-grid update. With the fractional-bin Fourier
cover its retained correlation has an explicit fifth-power lower bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers

lemma phi_rate (m : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    η^5 / (10^9 * ((m:ℝ)+2)^2) ≤
      (η^2/32) / (6*(2 + Real.exp 1 * (100/η^2 * (1+8*B m η+80/η)))) := by
  let P := 100/η^2 * (1+8*B m η+80/η)
  have hB := B_pos m hη
  have hp : 0 < P := by unfold P; positivity
  have h₂ : 1 ≤ ((m:ℝ)+2)^2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])
  have h₃ : η^3 ≤ 1 := pow_le_one₀ hη.le hη'
  have ht : η^3 * P ≤ 900000 * ((m:ℝ)+2)^2 := by
    calc
      _ = 100 * (η + 8000 * ((m:ℝ)+1) * (m+2) + 80) := by
        unfold P B
        field_simp
        ring
      _ ≤ _ := by nlinarith only [hη',h₂,show 0 ≤ (m:ℝ) by positivity]
  have he : η^3 * (2+Real.exp 1*P) ≤ 3000000*((m:ℝ)+2)^2 := by
    have hh := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (show 0 ≤ η^3*P by positivity)
    linarith only [h₂,h₃,ht,hh]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (η^2/32) * (192 * (η^3 * (2+Real.exp 1*P))) := by unfold P; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [he,h₂]) (by positivity)

variable {I S : Type} [Fintype I] [Fintype S] {p : ℕ} [NeZero p]
  {α y : I → ℝ} {g : ZMod p → ℝ} {z : S → ZMod p} {η R : ℝ} {m : ℕ}

theorem phi_update_nonneg (u : ZMod p → ℝ) :
    0 ≤ 𝔼 x, autocorrR u x * update m η R y (g ∘ z)
      (fun j => phi (α j) ∘ z) (fun j => phi (α j) x) :=
  update_nonneg m η R y (g ∘ z) (fun j => phi (α j) ∘ z)
    (out := fun j => phi (α j)) (fun j => phi_nonneg u (α j))

theorem phi_update_lower [Nonempty S]
    (hm : Fintype.card I ≤ 2^m) (hη : 0 < η) (hη' : η ≤ 1) (hR : 0 < R)
    (hg : Glue.unit g) (hz : Adequate η g (fun i => phi (α i)) z)
    (u : ZMod p → ℝ) (ξ : ZMod p) (hs : η^2/16 ≤ spectrum u ξ)
    (hscore : η/2 ≤ score g (chi ξ)) (i : I) (hi : y i ≤ R) (he : phi (α i) = chi ξ) :
    η^5 / (10^9 * ((m:ℝ)+2)^2) ≤ 𝔼 x, autocorrR u x * update m η R y (g ∘ z)
      (fun j => phi (α j) ∘ z) (fun j => phi (α j) x) := by
  refine (phi_rate m hη hη').trans (update_lower hm hη hR (by positivity) hg
    (phi_packed hη (B_pos m hη) hg α) hz (fun j => phi_nonneg u (α j)) i hi
    (by rw [he];exact hscore) ?_ hη')
  intro j hj
  rw [he] at hj
  exact le_trans (by linarith only [hs] : η^2/32 ≤ spectrum u ξ/2) (phi_close u (α j) ξ hj)

#print axioms phi_rate
#print axioms phi_update_nonneg
#print axioms phi_update_lower
end Cyclic.Orders.NearFour.Selector
end
