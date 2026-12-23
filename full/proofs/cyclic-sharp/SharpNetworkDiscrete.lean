import SharpNetworkDiscreteAtoms
import SharpNetworkDiscreteCentre
import SharpNetworkDiscreteProjection

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset MeasureTheory Filter
open scoped Classical ENNReal Pointwise BigOperators
set_option autoImplicit false

variable {G : Type} [MeasurableSpace G] {d n : ℕ}

namespace Coupling

variable {μ : Measure (Z d)} {ν : Measure (Four (Z d))}

lemma discrete_data (h : Coupling μ ν n) (S : Finset (Z d)) :
    Quad.Data (fun i : S => i.val) (fun i => μ.real {i.val}) (fun x =>
      ν.real {(x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val)}) := by
  let _ := h.finite
  refine ⟨Subtype.val_injective,fun _ => measureReal_nonneg,?_,fun _ => measureReal_nonneg,
    ?_,?_,?_,?_,?_⟩
  · refine (sum_finset_coe (fun z => μ.real {z}) S).trans_le ?_
    rw [sum_measureReal_singleton]
    have hh := ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ (S : Set (Z d)))).trans h.total)
    rw [ENNReal.toReal_one] at hh
    exact hh
  · rintro ⟨i,j,k,l⟩ hp
    apply ae_iff_of_countable.mp h.support (i.val,j.val,k.val,l.val)
    intro he
    change 0 < ν.real {(i.val,j.val,k.val,l.val)} at hp
    rw [measureReal_def,he,ENNReal.toReal_zero] at hp
    exact (lt_irrefl _ hp)
  · rintro ⟨i,j,k,l⟩
    exact atom_marginal μ ν measurable_omit1 h.marginal1 (i.val,j.val,k.val,l.val)
  · rintro ⟨i,j,k,l⟩
    exact atom_marginal μ ν measurable_omit2 h.marginal2 (i.val,j.val,k.val,l.val)
  · rintro ⟨i,j,k,l⟩
    exact atom_marginal μ ν measurable_omit3 h.marginal3 (i.val,j.val,k.val,l.val)
  · rintro ⟨i,j,k,l⟩
    exact atom_marginal μ ν measurable_omit4 h.marginal4 (i.val,j.val,k.val,l.val)

theorem discrete (h : Coupling μ ν n) (hn : 2 ≤ n) :
    ∃ W : Finset (Z d), rank W ≤ 142722*n ∧
      ENNReal.ofReal (eps (142722*n)) ≤ μ (W : Set (Z d)) := by
  let _ := h.finite
  obtain ⟨S,hm⟩ := h.finite_mass
  obtain ⟨W,_,hr,hw⟩ := (h.discrete_data S).retain (by omega : 2 ≤ n+1)
    (by simp only [Quad.Four,Fintype.sum_prod_type]; exact hm)
  have hc : 71361*(n+1) ≤ 142722*n := by omega
  refine ⟨W,hr.trans hc,?_⟩
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  have h₁ : eps (142722*n) ≤ eps (71361*(n+1)) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hc)
  apply (h₁.trans hw).trans
  apply (sum_finset_coe (fun i => if i ∈ W then μ.real {i} else 0) S).trans_le
  rw [← sum_filter,sum_measureReal_singleton]
  exact measureReal_mono (fun _ hh => (mem_filter.mp hh).2)

theorem discrete_map [AddCommGroup G] {σ : Measure G} {κ : Measure (Four G)}
    (h : Coupling σ κ n) (hn : 2 ≤ n) (f : G →+ Z d) (hf : Measurable f) :
    ∃ W : Finset (Z d), rank W ≤ 142722*n ∧
      ENNReal.ofReal (eps (142722*n)) ≤ σ (f ⁻¹' (W : Set (Z d))) := by
  obtain ⟨W,hr,hm⟩ := (h.map f hf).discrete hn
  rw [Measure.map_apply hf W.measurableSet] at hm
  exact ⟨W,hr,hm⟩

#print axioms discrete
#print axioms discrete_map

end Coupling
end Cyclic.Sharp.Euclid
end
