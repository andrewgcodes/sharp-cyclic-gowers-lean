import SharpShortThickProduct

/-! A popular subset with thick horizontal fibres in an actual product
of groups. A prescribed finite set of extra frequencies is allowed, at
cost only its rational rank. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical Matrix ENNReal
set_option autoImplicit false

/-- Transport a pointwise density bound along the kernel to every
nonempty fibre in product coordinates. -/
lemma fibre_of_shifts {Y T E : Type} [AddCommGroup Y] [AddCommGroup T] [AddCommGroup E]
    [MeasurableSpace Y] [MeasurableSpace T] [MeasurableSpace E] [MeasurableAdd T]
    (ν : Measure T) [ν.IsAddLeftInvariant] (e : E ≃+ Y × T)
    (he : Measurable e.symm) {B : Set E} (hB : MeasurableSet B) {ρ : ℝ}
    (hd : ∀ x ∈ B, ρ ≤ ν.real {t | x + e.symm (0,t) ∈ B}) (y : Y) :
    Restriction.fibre ν (e.symm ⁻¹' B) y = 0 ∨
      ρ ≤ Restriction.fibre ν (e.symm ⁻¹' B) y := by
  let S := {t | e.symm (y,t) ∈ B}
  have hs : MeasurableSet S := measurable_prodMk_left (he hB)
  change ν.real S = 0 ∨ ρ ≤ ν.real S
  rcases S.eq_empty_or_nonempty with h|⟨u,hu⟩
  · left
    rw [h,measureReal_empty]
  right
  have h : {t | e.symm (y,u) + e.symm (0,t) ∈ B} = (fun t => u+t) ⁻¹' S := by
    ext t
    simp only [S,Set.mem_ofPred_eq,Set.mem_preimage,← map_add,Prod.mk_add_mk,add_zero]
  have h' := hd (e.symm (y,u)) hu
  rw [h,(measurePreserving_add_left ν u).measureReal_preimage hs.nullMeasurableSet] at h'
  exact h'

def PopularStatement : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ) (D : Set (Ext M))
      (V : Finset (Z d)),
    2 ≤ n → MeasurableSet D → (Ext.label '' D).Finite → Size n D →
    Active M r → Narrow D r → eps n ≤ count M D →
    ∃ U : Finset (Z d), V ⊆ U ∧ (Split.freq U).rank ≤ C*n + rank V + r ∧
      (∀ i : Fin d, i.val < r → Pi.single i 1 ∈ U) ∧
      ∀ u : Split (Split.freq U),
        ∃ (A : Matrix (Fin m) (Fin (Split.freq U).rank) ℤ)
          (e : Ext M ≃+ Ext A × Torus (d-(Split.freq U).rank)),
          MeasurePreserving e (Ext.μ M) ((Ext.μ A).prod (haar (d-(Split.freq U).rank))) ∧
          MeasurePreserving e.symm ((Ext.μ A).prod (haar (d-(Split.freq U).rank))) (Ext.μ M) ∧
          (∀ t, e.symm (0,t) = Ext.mk M (u.kernelTorus t) 0) ∧
          (∀ x, ((e x).1.base,(e x).2) = u.torusEquiv x.base) ∧
          ∃ B ⊆ D, MeasurableSet B ∧ Ext.μ M B ≠ ∞ ∧
            eps (C*n) ≤ (Ext.μ M).real B ∧ (Ext.μ M).real B ≤ (2:ℝ)^n ∧
            ∀ y, Restriction.fibre (haar (d-(Split.freq U).rank)) (e.symm ⁻¹' B) y = 0 ∨
              eps (C*n) ≤ Restriction.fibre (haar (d-(Split.freq U).rank)) (e.symm ⁻¹' B) y

theorem popular : PopularStatement := by
  obtain ⟨C,hC,H⟩ := active
  refine ⟨C,hC,?_⟩
  intro d m n r M D V hn hD hl hs hM hnr hc
  obtain ⟨W,hr,hw⟩ := H M D hn hD hl hs hM hnr hc
  let U := W ∪ V ∪ axes d r
  have hu (i : Fin d) (hi : i.val < r) : Pi.single i 1 ∈ U :=
    mem_union_right _ (axis_mem hi)
  refine ⟨U,fun w h => mem_union_left _ (mem_union_right _ h),?_,hu,?_⟩
  · rw [Split.freq_rank]
    exact (rank_union_le _ _).trans (Nat.add_le_add
      ((rank_union_le _ _).trans (Nat.add_le_add hr le_rfl)) (axes_rank _ _))
  intro u
  obtain ⟨B,hBD,hB,hb,hth⟩ := hw u.kernelTorus u.measurable_kernelTorus
    (fun t i hi => u.kills_coord (hu i hi) t) (fun w h =>
      u.kills (mem_union_left _ (mem_union_left _ h)))
  have h : Supported D hl.toFinset := fun x hx => hl.mem_toFinset.mpr ⟨x,hx,rfl⟩
  have hf := Product.active_factor M hM hu
  let e := Product.equiv M u hf
  have he := Product.preserving_symm M u hf
  have hk : ∀ t, e.symm (0,t) = Ext.mk M (u.kernelTorus t) 0 := Product.kernel M u hM hu
  refine ⟨Product.reduced M u,e,Product.preserving M u hf,he,hk,Product.equiv_base M u hf,
    B,hBD,hB,ne_top_of_le_ne_top (finite_measure h) (measure_mono hBD),hb,
    (measureReal_mono hBD (finite_measure h)).trans (measure_bound hD h hs),?_⟩
  apply fibre_of_shifts _ e he.measurable hB
  intro x hx
  simp_rw [hk]
  exact hth x hx

#print axioms fibre_of_shifts
#print axioms popular
end Cyclic.Sharp.Thick
end
