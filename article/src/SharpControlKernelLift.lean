import SharpControlKernelRoot
import SharpControlKernel

/-!
# Short lifted steps modulo the kernel

For a sufficiently short target step b, its image membership follows
from the compact-cell chart. Raise b to a power comparable to 1/‖b‖,
still inside the chart, lift that power and take its unique root.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

lemma long_multiple {b R : ℝ} (hb : 0 < b) (hR : b ≤ R) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ)*b ≤ R ∧ R ≤ 2*n*b := by
  let n := ⌊R/b⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((one_le_div hb).mpr hR)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle : (n:ℝ) ≤ R/b := Nat.floor_le (div_nonneg (hb.le.trans hR) hb.le)
  refine ⟨n,hn,(le_div_iff₀ hb).mp hle,(div_le_iff₀ hb).mp ?_⟩
  have hlt : R/b < (n:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

namespace Filtered
variable (h : Filtered G J φ)
include h

lemma lift_image (hc : Continuous φ) (hs : ScaledAxes φ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : Vec d) (b : Vec e), ‖b‖ < δ →
      J.EquivMod (J.mul b (φ x)) (φ y) → ∃ a, ‖a‖ ≤ r ∧ φ a = b := by
  obtain ⟨R,_,hR⟩ := h.cell hs
  obtain ⟨δ,hδ,hδ'⟩ := h.uniform_chart hc R hr
  refine ⟨δ,hδ,fun x y b hb he => ?_⟩
  obtain ⟨u,hu,heu⟩ := hR x
  obtain ⟨v,hv,hev⟩ := hR y
  have hi := Model.motion_integral (Model.equiv_change heu hev he)
  obtain ⟨z,hz,hz',ha⟩ := hδ' u v b hu hv hb hi
  have heq := sub_eq_zero.mp (integral_small (hi.sub hz) hz')
  refine ⟨G.mul (G.mul v z) (G.inv u),ha.le,?_⟩
  rw [h.mul,h.mul,h.inv,← heq,J.motion_cancel]

theorem linear_lift (hc : Continuous φ) (hs : ScaledAxes φ) :
    ∃ R K : ℝ, 0 < R ∧ 0 ≤ K ∧ ∀ (x y : Vec d) (b : Vec e),
      ‖b‖ ≤ R → J.EquivMod (J.mul b (φ x)) (φ y) →
      ∃ a, ‖a‖ ≤ K * ‖b‖ ∧ φ a = b := by
  obtain ⟨r,hr,hroot⟩ := root_bound G
  obtain ⟨δ,hδ,hδ'⟩ := h.lift_image hc hs hr
  obtain ⟨C,hC⟩ := J.stepBound_exists
  have hpos := hC.pos
  let R := min 1 (δ/2) / C
  have hR : 0 < R := div_pos (lt_min zero_lt_one (half_pos hδ)) hpos
  have hR' : C*R ≤ 1 ∧ C*R < δ := by
    unfold R
    rw [mul_div_cancel₀ _ hpos.ne']
    exact ⟨min_le_left _ _,(min_le_right _ _).trans_lt (by linarith)⟩
  refine ⟨R,2/R,hR,by positivity,fun x y b hb he => ?_⟩
  by_cases hz : b = 0
  · subst b
    exact ⟨0,by simp,h.zero⟩
  obtain ⟨n,hn,hb',hbig⟩ := long_multiple (norm_pos_iff.mpr hz) hb
  have hh : C*(n*‖b‖) ≤ C*R := mul_le_mul_of_nonneg_left hb' hpos.le
  have hsmall : ‖b‖ < δ :=
    hb.trans_lt ((le_mul_of_one_le_left hR.le hC.one).trans_lt hR'.2)
  obtain ⟨a,_,ha⟩ := hδ' x y b hsmall he
  have hpow := hC.short (pow_chain J b n) (hh.trans hR'.1)
  have hstep : J.EquivMod (J.mul (J.pow b n) (φ 0)) (φ (G.pow a n)) := by
    rw [h.zero,J.mul_zero,h.pow,ha]
  obtain ⟨z,hz,hz'⟩ := hδ' 0 _ _ (hpow.trans_lt (hh.trans_lt hR'.2)) hstep
  obtain ⟨u,hu⟩ := root_exists G hn z
  refine ⟨u,?_,pow_injective J hn (by rw [← h.pow,hu,hz'])⟩
  have h1 := hroot n u (by rwa [hu])
  rw [div_mul_eq_mul_div,le_div_iff₀ hR]
  calc
    _ ≤ ‖u‖ * (2*n*‖b‖) := mul_le_mul_of_nonneg_left hbig (norm_nonneg _)
    _ = (n*‖u‖) * (2*‖b‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h1

#print axioms lift_image
#print axioms linear_lift
end Filtered
end Cyclic.Sharp.Transfer
