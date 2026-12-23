import SharpPartnersMeasureDefs

/-! A relation of positive pair mass has a popular fixed centre.
The relation itself need not be measurable. -/

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset MeasureTheory Filter
open scoped Classical ENNReal Pointwise BigOperators
set_option autoImplicit false

variable {G : Type} [MeasurableSpace G] {d n : ℕ}

theorem pair_centre {μ : Measure G} {κ : Measure (G × G)} (R : G → G → Prop)
    (hμ : μ Set.univ ≤ 1) (hm : ENNReal.ofReal (eps n) ≤ κ Set.univ)
    (hd : κ ≤ μ.prod μ) (hs : ∀ᵐ z ∂κ, R z.1 z.2) :
    ∃ y, ENNReal.ofReal (eps n/2) ≤ μ {x | R x y} := by
  let _ : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨T,hT,hmeas,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hs)
  have hm' : ENNReal.ofReal (eps n) ≤ (μ.prod μ) Tᶜ := by
    have h : κ Tᶜ = κ Set.univ := by
      rw [measure_compl hmeas (by rw [hnull]; exact ENNReal.zero_ne_top),hnull,tsub_zero]
    exact (hm.trans_eq h.symm).trans (hd _)
  have hp : 0 < eps n := by unfold eps; positivity
  have hlt : ENNReal.ofReal (eps n/2) < ENNReal.ofReal (eps n) :=
    (ENNReal.ofReal_lt_ofReal_iff hp).mpr (by linarith)
  by_contra! hx
  apply hlt.not_ge
  apply hm'.trans
  rw [Measure.prod_apply_symm hmeas.compl]
  calc
    _ ≤ ∫⁻ _ : G, ENNReal.ofReal (eps n/2) ∂μ := by
      apply lintegral_mono
      intro y
      apply le_trans _ (hx y).le
      apply measure_mono
      intro x he
      exact of_not_not (fun h => he (hT h))
    _ ≤ _ := by rw [lintegral_const]; exact mul_le_of_le_one_right' hμ

#print axioms pair_centre

end Cyclic.Sharp.Euclid
end
