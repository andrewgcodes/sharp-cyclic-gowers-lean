import SharpControlBranch

/-!
# Passing to a finite cover before periodization

The real group map need not send all source lattice points to target
lattice points. It suffices that integral images reflect integrality,
and that some positive integer multiple of each coordinate generator
has integral image. We deduce a seminorm bound independent of the test
curve, without a quantitative index or a differentiability hypothesis.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e D : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e} {L : ℝ}

lemma quotient_bound (G : Model d) (x y : Vec d) : G.dist x y ≤ 2 := by
  have h (z : Vec d) : G.dist 0 z ≤ 1 := by
    obtain ⟨w,he,hw⟩ := G.fundamental z
    rw [G.dist_congr (Model.EquivMod.refl 0) he]
    simpa only [G.mul_zero] using (G.dist_step w 0).trans hw.norm_le
  exact (G.dist_triangle x 0 y).trans (by rw [G.dist_symm x 0];linarith [h x,h y])

theorem Filtered.inverse_bound (h : Filtered G J φ) (hc : Continuous φ)
    (hd : ∀ x, integral (φ x) → integral x) (hs : ScaledAxes φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, G.dist x y ≤ L * J.dist (φ x) (φ y) := by
  obtain ⟨r,K,hr,hK,hk⟩ := h.local_inverse hc hd
  obtain ⟨δ,hδ,hδ'⟩ := h.lift_small hc hd hs hr
  obtain ⟨C,hC⟩ := J.stepBound_exists
  have hpos := hC.pos
  let ε := min 1 δ
  have hε : 0 < ε := lt_min zero_lt_one hδ
  refine ⟨max K (2/ε) * C,by positivity,fun x y => ?_⟩
  have h0 := J.dist_nonneg (φ x) (φ y)
  rw [mul_assoc]
  rcases lt_or_ge (C * J.dist (φ x) (φ y)) ε with he|he
  · obtain ⟨b,hb,hb'⟩ := hC.displacement (he.trans_le (min_le_left _ _))
    obtain ⟨a,ha,hφ,heq⟩ := hδ' x y b (hb'.trans_lt (he.trans_le (min_le_right _ _))) hb
    rw [G.dist_congr (Model.EquivMod.refl x) heq.symm]
    have h' := hk a ha
    rw [hφ] at h'
    exact (G.dist_step a x).trans
      (h'.trans (mul_le_mul (le_max_left _ _) hb' (norm_nonneg _) (le_max_of_le_left hK)))
  calc
    _ ≤ 2 := quotient_bound G x y
    _ = (2/ε)*ε := (div_mul_cancel₀ _ hε.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) he hε.le (le_max_of_le_left hK)

theorem Source.cover_of_embedding {s : Source} (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (he : e ≤ D) (hr : J.Rationality 2) (hp : J.PresentationHeight 2)
    {ψ : Vec s.d → Vec e} (hψ : Filtered s.G J ψ) (hc : Continuous ψ)
    (hd : ∀ x, integral (ψ x) → integral x) (hs : ScaledAxes ψ) :
    s.Cover D := by
  obtain ⟨K,hK,h⟩ := hψ.inverse_bound hc hd hs
  apply Source.cover_of_filtered hF.invariant hF.1 he hr hp hψ (mul_nonneg hL hK)
  intro x y
  rw [mul_assoc]
  exact (hF.2 x y).trans (mul_le_mul_of_nonneg_left (h x y) hL)

#print axioms Filtered.inverse_bound
#print axioms Source.cover_of_embedding
end Cyclic.Sharp.Transfer
