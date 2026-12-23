import SharpCoordClock

/-! The same rounded velocities work in the presence of the clock.
In fact one can add any scalar error tending to zero, independently
for each label, and allow arbitrary positive periods. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Vertical Sparse
open scoped Classical
set_option autoImplicit false
variable {d p r : ℕ} {G : Model d}

open Filter Topology

theorem approx_avoid_perturbed {x : Vec d} {l : Z d} (hx : ∀ z : ℤ, pairing l x ≠ z)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → ¬∃ z : ℤ, pairing l ((p:ℝ)⁻¹ • approx x p) + a p = z := by
  have ht : Tendsto (fun p : ℕ => pairing l ((p:ℝ)⁻¹ • approx x p) + a p) atTop (𝓝 (pairing l x)) := by
    simpa only [Function.comp_def,add_zero] using
      (((pairing l).continuous_of_finiteDimensional.tendsto x).comp (approx_tendsto x)).add ha
  have hn : pairing l x ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z,hz⟩
    exact hx z hz.symm
  have he := ht.eventually (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.eventually_mem hn)
  obtain ⟨P,hP⟩ := eventually_atTop.mp he
  refine ⟨P,fun p hp => ?_⟩
  rintro ⟨z,hz⟩
  exact hP p hp ⟨z,hz.symm⟩

theorem joint_free_all (G : Model d) :
    ∃ u : ∀ p : ℕ, [NeZero p] → Cycle G p, ∀ l, Horizontal G l → ∀ a : ℕ → ℝ,
      Tendsto a atTop (𝓝 0) → ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p →
        ¬∃ z : ℤ, pairing l ((u p).path 1) + a p = z := by
  obtain ⟨x,hx⟩ := exists_irrational d
  refine ⟨fun p _ => approxCycle G x p,fun l hl a ha => ?_⟩
  obtain ⟨P,hP⟩ := approx_avoid_perturbed (hx l hl.1) ha
  refine ⟨P,fun p _ hp => ?_⟩
  simp only [approxCycle,cycleTo_horizontal G p _ _ l hl]
  exact hP p hp

theorem joint_free_cycles (G : Model d) : ∃ u, JointFree (G := G) u := by
  obtain ⟨u,hu⟩ := joint_free_all G
  refine ⟨u,fun l hl c => ?_⟩
  have ht : Tendsto (fun p : ℕ => (p:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun p : ℕ => (c:ℝ)/p) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using ht.const_mul (c:ℝ)
  obtain ⟨P,hP⟩ := hu l hl _ hc
  exact ⟨P,fun p _ _ hp => hP p hp⟩

#print axioms approx_avoid_perturbed
#print axioms joint_free_all
#print axioms joint_free_cycles
end Cyclic.Sharp.Obstruction
