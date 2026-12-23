import SharpControlKernelLift

/-!
# Exact descent of a Lipschitz readout constant on the real fibres

The seminorm loss K depends only on the fixed geometry. The extension
from the image to the whole target contributes a further factor √2.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e D : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  {L : ℝ} {F : Vec d → ℂ}

namespace Filtered
variable (h : Filtered G J φ)
include h

/-- The same constant works for all source seminorms and readouts. -/
theorem kernel_bound (hc : Continuous φ) (hs : ScaledAxes φ)
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℝ} {F : Vec d → ℂ}, G.Decoder 1 L F → 0 ≤ L →
      (∀ x y, φ x = φ y → F x = F y) →
      ∀ x y, ‖F x - F y‖ ≤ L*K * J.dist (φ x) (φ y) := by
  obtain ⟨r,A,hr,hA,hstep⟩ := h.linear_lift hc hs
  obtain ⟨C,hC⟩ := J.stepBound_exists
  have hpos := hC.pos
  let δ := min 1 r
  have hδ : 0 < δ := lt_min zero_lt_one hr
  refine ⟨max A (2/δ) * C,by positivity,?_⟩
  intro L F hF hL hf x y
  have h0 := J.dist_nonneg (φ x) (φ y)
  rw [mul_assoc L,mul_assoc]
  rcases lt_or_ge (C * J.dist (φ x) (φ y)) δ with hl|hl
  · obtain ⟨b,hb,hb'⟩ := hC.displacement (hl.trans_le (min_le_left _ _))
    obtain ⟨a,ha,he⟩ := hstep x y b (hb'.trans (hl.le.trans (min_le_right _ _))) hb
    have hy : J.EquivMod (φ (G.mul a x)) (φ y) := by rw [h.mul,he];exact hb
    have hx := h.constant_on_cosets hd hF.invariant hf hy
    rw [← hx,norm_sub_rev]
    exact (hF.step hL a x).trans (mul_le_mul_of_nonneg_left (ha.trans
      (mul_le_mul (le_max_left _ _) hb' (norm_nonneg _) (le_max_of_le_left hA))) hL)
  apply (hF.2 x y).trans
  apply mul_le_mul_of_nonneg_left _ hL
  calc
    _ ≤ 2 := quotient_bound G x y
    _ = (2/δ)*δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) hl hδ.le (le_max_of_le_left hA)

theorem exact_readout (hc : Continuous φ) (hq : ∀ i, RatVec (φ (axis i 1)))
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℝ} {F : Vec d → ℂ}, G.Decoder 1 L F → 0 ≤ L →
      (∀ x y, φ x = φ y → F x = F y) →
      ∃ W, J.Decoder 1 (Real.sqrt 2 * (L*K)) W ∧ ∀ x, W (φ x) = F x := by
  obtain ⟨K,hK,he⟩ := h.kernel_bound hc (h.scaledAxes hq) hd
  exact ⟨K,hK,fun hF hL hf => J.extend_decoder φ _ (mul_nonneg hL hK)
    hF.1 (he hF hL hf)⟩

end Filtered

theorem Source.cover_of_kernel {s : Source} {ψ : Vec s.d → Vec e}
    (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L) (he : e ≤ D)
    (hr : J.Rationality 2) (hp : J.PresentationHeight 2)
    (h : Filtered s.G J ψ) (hc : Continuous ψ) (hq : ∀ i, RatVec (ψ (axis i 1)))
    (hd : ∀ x, integral (ψ x) → ∃ y, integral y ∧ ψ x = ψ y)
    (hf : ∀ x y, ψ x = ψ y → s.F x = s.F y) :
    s.Cover D := by
  obtain ⟨K,hK,hb⟩ := h.kernel_bound hc (h.scaledAxes hq) hd
  exact Source.cover_of_filtered hF.invariant hF.1 he hr hp h (mul_nonneg hL hK) (hb hF hL hf)

#print axioms Filtered.kernel_bound
#print axioms Filtered.exact_readout
#print axioms Source.cover_of_kernel
end Cyclic.Sharp.Transfer
