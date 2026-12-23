import SharpShortThick
import SharpNetworkSplitFreq

/-! A concrete choice of the annihilating subtorus. Including the active
coordinate vectors costs at most the number of active coordinates. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical Matrix ENNReal
set_option autoImplicit false
variable {d m r : ℕ}

def axes (d r : ℕ) : Finset (Z d) :=
  (univ.filter (fun i : Fin d => i.val < r)).image fun i => Pi.single i 1

lemma axis_mem {i : Fin d} (hi : i.val < r) : Pi.single i 1 ∈ axes d r :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)

lemma axes_card (d r : ℕ) : (axes d r).card ≤ r := by
  refine card_image_le.trans ((card_le_card_of_injOn (t := range r) Fin.val ?_
    Fin.val_injective.injOn).trans_eq (card_range _))
  intro i hi
  exact mem_range.mpr (mem_filter.mp hi).2

lemma rank_union_le (W V : Finset (Z d)) : rank (W ∪ V) ≤ rank W + rank V := by
  unfold rank
  rw [coe_union,Set.image_union,Submodule.span_union,
    ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

lemma axes_rank (d r : ℕ) : rank (axes d r) ≤ r := by
  rw [← Split.freq_rank]
  exact ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)).trans (axes_card d r)

theorem active_split :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (D : Set (Ext M)),
      2 ≤ n → MeasurableSet D → (Ext.label '' D).Finite → Size n D →
      Active M r → Narrow D r → eps n ≤ count M D →
      ∃ U : Finset (Z d), (Split.freq U).rank ≤ C*n + r ∧
        (∀ i : Fin d, i.val < r → Pi.single i 1 ∈ U) ∧
        ∀ u : Split (Split.freq U),
          ∃ B ⊆ D, MeasurableSet B ∧ Ext.μ M B ≠ ∞ ∧
            eps (C*n) ≤ (Ext.μ M).real B ∧ (Ext.μ M).real B ≤ (2:ℝ)^n ∧
            ∀ x ∈ B, eps (C*n) ≤ (haar (d - (Split.freq U).rank)).real
              {t | x + Ext.mk M (u.kernelTorus t) 0 ∈ B} := by
  obtain ⟨C,hC,H⟩ := active
  refine ⟨C,hC,?_⟩
  intro d m n r M D hn hD hl hs hM hnr hc
  obtain ⟨W,hr,hw⟩ := H M D hn hD hl hs hM hnr hc
  let U := W ∪ axes d r
  have hu (i : Fin d) (hi : i.val < r) : Pi.single i 1 ∈ U :=
    mem_union_right _ (axis_mem hi)
  refine ⟨U,?_,hu,?_⟩
  · rw [Split.freq_rank]
    exact (rank_union_le _ _).trans (Nat.add_le_add hr (axes_rank _ _))
  intro u
  obtain ⟨B,hBD,hB,hb,hth⟩ := hw u.kernelTorus u.measurable_kernelTorus
    (fun t i hi => u.kills_coord (hu i hi) t) (fun w h => u.kills (mem_union_left _ h))
  have h : Supported D hl.toFinset := fun x hx => hl.mem_toFinset.mpr ⟨x,hx,rfl⟩
  exact ⟨B,hBD,hB,ne_top_of_le_ne_top (finite_measure h) (measure_mono hBD),hb,
    (measureReal_mono hBD (finite_measure h)).trans (measure_bound hD h hs), hth⟩

#print axioms active_split
end Cyclic.Sharp.Thick
end
