import OrdersDescentNearFourRates

/-! Realization of the sampled array. Each family stores a single
copy of the unmarked entries and one copy of the ideal per probe.
The loss at every occurrence is measured on the full sample array. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Gowers.Glue (X)
set_option autoImplicit false

theorem Parallel.increase {p k R : ℕ} {L L' : ℝ} {g : X p k → ℝ}
    (h : Parallel p k R L g) (hle : L ≤ L') : Parallel p k R L' g := by
  obtain ⟨r,s,m,hm,hsize,u,hu,hg⟩ := h
  exact ⟨r,s,m,hm,hsize,u,hu,fun x y δ hδ he =>
    (hg x y δ hδ he).trans (mul_le_mul_of_nonneg_right hle hδ)⟩

open Probe in
theorem realize_arrays (b : ℕ) (hb : 1 ≤ b) : RealizeArrays b := by
  intro A hA
  obtain ⟨c,_,hc⟩ := Align.control
  let C := threshold A c
  have hC : (A+1)*64 ≤ C := Nat.le_add_left _ _
  refine ⟨C,by omega,?_⟩
  intro t p k _ ht hk g hg
  refine (parallel (by positivity) hk (covers hc hb ht hC) hg).increase ?_
  rw [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_right_comm (ambient A),← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Restriction to an affine diagonal retains the same parallel metric
estimate and gives the exact shared dimension count at each factor. -/
theorem Parallel.affine {p k R : ℕ} {L : ℝ} {g : X p k → ℝ}
    (h : Parallel p k R L g) {H : Type} [AddCommGroup H]
    (a : X p k) (φ : H →+ X p k) :
    ∃ (r s m : Fin (2*k) → ℕ) (_hm : ∀ i, NeZero (m i)),
      (∀ i, r i ≤ R ∧ s i ≤ R ∧ m i ≤ R) ∧
      (∀ i, (shear (r i) (s i)).dim (m i) ≤
        4*(r i+s i+1)^2 + m i*(r i+s i+1)) ∧
      ∃ u : ∀ i, H → Vec ((shear (r i) (s i)).dim (m i)),
        (∀ i, ((shear (r i) (s i)).model (m i)).Polynomial (u i)) ∧
        ∀ x y δ, 0 ≤ δ →
          (∀ i, ((shear (r i) (s i)).model (m i)).dist (u i x) (u i y) ≤ δ) →
          |g (a + φ x) - g (a + φ y)| ≤ L*δ := by
  obtain ⟨r,s,m,hm,hsize,u,hu,hg⟩ := h
  exact ⟨r,s,m,hm,hsize,fun i => shear_dim _ _ _,fun i x => u i (a + φ x),
    fun i => (hu i).comp_add φ a,fun x y => hg (a+φ x) (a+φ y)⟩

#print axioms realize_arrays
#print axioms Parallel.affine
end Cyclic.Orders.NearFour
end
