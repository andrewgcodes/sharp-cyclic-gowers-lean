import SharpNetwork
import SharpPartnersMeasureMap

/-! Countable additive labels. The finite truncation is made only after
the marginal bounds, so there is no rescaling of the original weights. -/

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset MeasureTheory Filter
open scoped Classical ENNReal Pointwise BigOperators
set_option autoImplicit false

variable {G : Type} [MeasurableSpace G] {d n : ℕ}

theorem truncate_measure [Countable G] [MeasurableSingletonClass G]
    (ν : Measure G) (h : ENNReal.ofReal (eps n) ≤ ν Set.univ) :
    ∃ S : Finset G, ENNReal.ofReal (eps (n+1)) ≤ ν S := by
  have he : ENNReal.ofReal (eps (n+1)) < ν Set.univ := by
    apply lt_of_lt_of_le _ h
    have h₀ : 0 < eps n := by unfold eps; positivity
    rw [ENNReal.ofReal_lt_ofReal_iff h₀]
    have e : eps (n+1) = eps n / 2 := by rw [eps,eps,pow_succ,div_div]
    linarith
  have hd : Pairwise (fun x y : G => Disjoint ({x} : Set G) {y}) :=
    fun _ _ h => Set.disjoint_singleton.mpr h
  have e : ν Set.univ = ∑' x : G, ν {x} := by
    rw [← Set.iUnion_of_singleton G]
    exact measure_iUnion hd (fun x => measurableSet_singleton x)
  rw [e,ENNReal.tsum_eq_iSup_sum] at he
  by_contra! hn
  apply he.not_ge
  apply iSup_le
  intro S
  rw [sum_measure_singleton]
  exact (hn S).le

def fourthPower (S : Finset G) := S ×ˢ (S ×ˢ (S ×ˢ S))

omit [MeasurableSpace G] in
lemma enclose (X : Finset (Four G)) : ∃ S : Finset G, X ⊆ fourthPower S := by
  let S := X.biUnion fun z => ({z.1,z.2.1,z.2.2.1,z.2.2.2} : Finset G)
  refine ⟨S,?_⟩
  intro z hz
  have he : ({z.1,z.2.1,z.2.2.1,z.2.2.2} : Finset G) ⊆ S :=
    fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩
  exact mem_product.mpr ⟨he (by simp),mem_product.mpr
    ⟨he (by simp),mem_product.mpr ⟨he (by simp),he (by simp)⟩⟩⟩

lemma atom_marginal [MeasurableSingletonClass G] (μ : Measure G) [IsFiniteMeasure μ]
    (ν : Measure (Four G)) {π : Four G → Three G} (hp : Measurable π)
    (h : ν.map π ≤ μ.prod (μ.prod μ)) (x : Four G) :
    ν.real {x} ≤ μ.real {(π x).1} * μ.real {(π x).2.1} * μ.real {(π x).2.2} := by
  have hc : ν {x} ≤ (μ.prod (μ.prod μ)) {π x} := by
    apply le_trans _ (h _)
    rw [Measure.map_apply hp (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.mpr rfl)
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) hc
  have he : ({π x} : Set (Three G)) =
      {(π x).1} ×ˢ ({(π x).2.1} ×ˢ {(π x).2.2}) := by rw [Set.singleton_prod_singleton,
        Set.singleton_prod_singleton]
  rw [he,Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc] at hm
  exact hm

variable [AddCommGroup G] {μ : Measure G} {ν : Measure (Four G)}

lemma Coupling.finite_quad (h : Coupling μ ν n) : IsFiniteMeasure ν := by
  let _ := h.finite
  have hh := h.marginal1 Set.univ
  rw [Measure.map_apply measurable_omit1 MeasurableSet.univ,Set.preimage_univ] at hh
  exact ⟨hh.trans_lt (measure_lt_top _ _)⟩

theorem Coupling.finite_mass [Countable G] [MeasurableSingletonClass G]
    (h : Coupling μ ν n) :
    ∃ S : Finset G, eps (n+1) ≤ ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S,
      ν.real {(i.val,j.val,k.val,l.val)} := by
  let _ := h.finite_quad
  obtain ⟨X,hx⟩ := truncate_measure ν h.mass
  obtain ⟨S,hs⟩ := enclose X
  have hm := hx.trans (measure_mono (show (↑X : Set (Four G)) ⊆ ↑(fourthPower S) from hs))
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at hm
  change _ ≤ ν.real _ at hm
  rw [← sum_measureReal_singleton] at hm
  refine ⟨S,hm.trans_eq ?_⟩
  simp only [fourthPower,sum_product]
  refine Eq.trans ?_ (sum_finset_coe (fun i => ∑ j : S, ∑ k : S, ∑ l : S, ν.real {(i,j.val,k.val,l.val)}) S).symm
  apply sum_congr rfl
  intro i _
  refine Eq.trans ?_ (sum_finset_coe (fun j => ∑ k : S, ∑ l : S, ν.real {(i,j,k.val,l.val)}) S).symm
  apply sum_congr rfl
  intro j _
  refine Eq.trans ?_ (sum_finset_coe (fun k => ∑ l : S, ν.real {(i,j,k,l.val)}) S).symm
  exact sum_congr rfl (fun k _ => (sum_finset_coe (fun l => ν.real {(i,j,k,l)}) S).symm)

#print axioms atom_marginal
#print axioms Coupling.finite_mass

end Cyclic.Sharp.Euclid
end
