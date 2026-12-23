import OrdersPartnersAverageL2

noncomputable section
namespace Cyclic.Orders.Nil
open Finset MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option autoImplicit false

variable {Y L : Type} [TopologicalSpace Y] [MeasurableSpace Y] [Group L] [TopologicalSpace L]
variable {μ : Measure Y} {ρ : Measure (Y × Y)} {R : L → Y → Y}

namespace FaceLaw
open Averaging
variable [BorelSpace Y] (h : FaceLaw μ ρ R)

variable {A B : Y → ℂ}

include h

omit [BorelSpace Y] in
lemma joint_integral (ha : MemLp A 2 μ) (hb : MemLp B 2 μ) :
    h.joint (ha.toLp A) (hb.toLp B) = ∫ p, A p.1 * conj (B p.2) ∂ρ := by
  rw [joint,L2.inner_def]
  apply integral_congr_ae
  have hx := h.fst.quasiMeasurePreserving.ae ha.coeFn_toLp
  have hy := h.snd.quasiMeasurePreserving.ae hb.coeFn_toLp
  filter_upwards [hx,hy,pull_ae h.fst (ha.toLp A),pull_ae h.snd (hb.toLp B)] with p h₁ h₂ h₃ h₄
  rw [RCLike.inner_apply,h₃,h₄,h₁,h₂]

lemma translate_integral (ha : MemLp A 2 μ) (hb : MemLp B 2 μ) (l : L) :
    ⟪h.translate l (hb.toLp B),ha.toLp A⟫_ℂ = ∫ y, A y * conj (B (R l y)) ∂μ := by
  change ⟪pull (h.preserving l) (hb.toLp B),ha.toLp A⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hy := (h.preserving l).quasiMeasurePreserving.ae hb.coeFn_toLp
  filter_upwards [ha.coeFn_toLp,hy,pull_ae (h.preserving l) (hb.toLp B)] with y h₁ h₂ h₃
  rw [RCLike.inner_apply,h₃,h₁,h₂]

variable [SecondCountableTopology Y] [IsTopologicalGroup L]
    [LocallyCompactSpace L] [SecondCountableTopology L]

/-- A uniform bound on correlations at fixed group displacements
controls the whole joining. No choice of an orbit section is needed. -/
theorem fixed_memLp [SFinite μ] (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    {δ : ℝ} (hl : ∀ l, ‖∫ y, A y * conj (B (R l y)) ∂μ‖ ≤ δ) :
    ‖∫ p, A p.1 * conj (B p.2) ∂ρ‖ ≤ δ := by
  rw [← h.joint_integral ha hb]
  apply h.fixed_L2
  intro l
  rw [h.translate_integral ha hb]
  exact hl l

theorem cs_memLp [SFinite μ] (ha : MemLp A 2 μ) (hb : MemLp B 2 μ) :
    ‖∫ p, A p.1 * conj (B p.2) ∂ρ‖^2 ≤
      ‖∫ p, A p.1 * conj (A p.2) ∂ρ‖ * ‖∫ p, B p.1 * conj (B p.2) ∂ρ‖ := by
  rw [← h.joint_integral ha hb,← h.joint_integral ha ha,← h.joint_integral hb hb]
  exact h.cs_L2 _ _

theorem diag_memLp [SFinite μ] (ha : MemLp A 2 μ) :
    (∫ p, A p.1 * conj (A p.2) ∂ρ) = ↑‖∫ p, A p.1 * conj (A p.2) ∂ρ‖ := by
  rw [← h.joint_integral ha ha]
  exact h.diag_L2 _

variable [CompactSpace Y] [IsFiniteMeasure μ]

omit h [SecondCountableTopology Y] in
lemma memLp_of_cont (ha : Continuous A) : MemLp A 2 μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  exact MemLp.of_bound ha.aestronglyMeasurable C (ae_of_all _ fun y => hC y (Set.mem_univ _))

theorem fixed (ha : Continuous A) (hb : Continuous B)
    {δ : ℝ} (hl : ∀ l, ‖∫ y, A y * conj (B (R l y)) ∂μ‖ ≤ δ) :
    ‖∫ p, A p.1 * conj (B p.2) ∂ρ‖ ≤ δ :=
  h.fixed_memLp (memLp_of_cont ha) (memLp_of_cont hb) hl

theorem cs (ha : Continuous A) (hb : Continuous B) :
    ‖∫ p, A p.1 * conj (B p.2) ∂ρ‖^2 ≤
      ‖∫ p, A p.1 * conj (A p.2) ∂ρ‖ * ‖∫ p, B p.1 * conj (B p.2) ∂ρ‖ :=
  h.cs_memLp (memLp_of_cont ha) (memLp_of_cont hb)

theorem diag (ha : Continuous A) :
    (∫ p, A p.1 * conj (A p.2) ∂ρ) = ↑‖∫ p, A p.1 * conj (A p.2) ∂ρ‖ :=
  h.diag_memLp (memLp_of_cont ha)

#print axioms fixed
#print axioms cs
#print axioms diag
end FaceLaw

end Cyclic.Orders.Nil
end
