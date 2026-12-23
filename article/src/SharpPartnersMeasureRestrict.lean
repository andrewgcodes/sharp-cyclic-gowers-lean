import SharpPartnersMeasureMap

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G]
  {μ : Measure G} {ν : Measure (Four G)} {n : ℕ} {S : Set G}

def allFour (S : Set G) := S ×ˢ (S ×ˢ (S ×ˢ S))

omit [AddCommGroup G] in
lemma restrictMarginal [SFinite μ]
    {f : Four G → Three G} (hf : Measurable f)
    (hs : MeasurableSet S) (h : allFour S ⊆ f ⁻¹' (S ×ˢ S ×ˢ S))
    (hm : ν.map f ≤ μ.prod (μ.prod μ)) :
    (ν.restrict (allFour S)).map f ≤ (μ.restrict S).prod ((μ.restrict S).prod (μ.restrict S)) := by
  rw [Measure.prod_restrict,Measure.prod_restrict]
  apply le_trans _ (Measure.restrict_mono (Set.Subset.refl _) hm)
  rw [Measure.restrict_map hf (hs.prod (hs.prod hs))]
  exact Measure.map_mono (Measure.restrict_mono h le_rfl) hf

omit [AddCommGroup G] in
lemma box_bound [SFinite μ] {f : Four G → Three G} (hf : Measurable f)
    (hm : ν.map f ≤ μ.prod (μ.prod μ)) {A B C : Set G} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hc : MeasurableSet C) :
    ν (f ⁻¹' (A ×ˢ B ×ˢ C)) ≤ μ A * (μ B * μ C) := by
  rw [← Measure.map_apply hf (ha.prod (hb.prod hc)),← Measure.prod_prod,← Measure.prod_prod]
  exact hm _

lemma Coupling.compl_bound (h : Coupling μ ν n) (hs : MeasurableSet S) :
    ν (allFour S)ᶜ ≤ μ Sᶜ + μ Sᶜ + (μ Sᶜ + μ Sᶜ) := by
  let _ : IsFiniteMeasure μ := h.finite
  have h₁ := box_bound measurable_omit4 h.marginal4 hs.compl MeasurableSet.univ MeasurableSet.univ
  have h₂ := box_bound measurable_omit4 h.marginal4 MeasurableSet.univ hs.compl MeasurableSet.univ
  have h₃ := box_bound measurable_omit4 h.marginal4 MeasurableSet.univ MeasurableSet.univ hs.compl
  have h₄ := box_bound measurable_omit1 h.marginal1 MeasurableSet.univ MeasurableSet.univ hs.compl
  have h₀ : μ Set.univ * μ Set.univ ≤ 1 := mul_le_one₀ h.total (by positivity) h.total
  have h₁' := h₁.trans (mul_le_of_le_one_right (by positivity) h₀)
  have h₂' := h₂.trans (mul_le_of_le_one_left (by positivity) h.total |>.trans
    (mul_le_of_le_one_right (by positivity) h.total))
  have ht : μ Set.univ * (μ Set.univ * μ Sᶜ) ≤ μ Sᶜ :=
    (mul_le_of_le_one_left (by positivity) h.total).trans (mul_le_of_le_one_left (by positivity) h.total)
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h₁' h₂'))
    ((measure_union_le _ _).trans (add_le_add (h₃.trans ht) (h₄.trans ht)))))
  apply measure_mono
  intro z hz
  simp only [allFour,Set.mem_compl_iff,Set.mem_prod,omit1,omit4,Set.mem_union,Set.mem_preimage,
    Set.mem_univ,true_and,and_true] at hz ⊢
  tauto

lemma eps_double (n : ℕ) :
    ENNReal.ofReal (eps (n+1)) + ENNReal.ofReal (eps (n+1)) = ENNReal.ofReal (eps n) := by
  rw [eps,eps,← ENNReal.ofReal_add (by positivity) (by positivity),pow_succ]
  congr 1
  field_simp
  ring

/-- A loss of at most ε/8 in the base law costs at most ε/2 on the
four slots together. The restricted marginals retain constant one. -/
theorem Coupling.restrict (h : Coupling μ ν n) (hs : MeasurableSet S)
    (hb : μ Sᶜ ≤ ENNReal.ofReal (eps (n+3))) :
    Coupling (μ.restrict S) (ν.restrict (allFour S)) (n+1) := by
  let _ : IsFiniteMeasure μ := h.finite
  refine ⟨(Measure.restrict_le_self _).trans h.total,?_,ae_restrict_of_ae h.support,
    restrictMarginal measurable_omit1 hs (fun _ hx => hx.2) h.marginal1,
    restrictMarginal measurable_omit2 hs (fun _ hx => ⟨hx.1,hx.2.2⟩) h.marginal2,
    restrictMarginal measurable_omit3 hs (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.2⟩) h.marginal3,
    restrictMarginal measurable_omit4 hs (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩) h.marginal4⟩
  have hu := (h.compl_bound hs).trans (add_le_add (add_le_add hb hb) (add_le_add hb hb))
  rw [eps_double (n+2),eps_double (n+1)] at hu
  rw [Measure.restrict_apply_univ]
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  rw [eps_double]
  apply h.mass.trans
  rw [← measure_add_measure_compl (show MeasurableSet (allFour S) from
    hs.prod (hs.prod (hs.prod hs)))]
  exact add_le_add le_rfl hu

#print axioms Coupling.restrict

end Cyclic.Sharp.Euclid
end
