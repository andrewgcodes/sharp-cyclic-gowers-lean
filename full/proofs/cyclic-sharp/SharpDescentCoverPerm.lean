import SharpDescentCoverDefs

/-! Reindex the five independent degree-one horizontal mask parameters
and the five discrete affine label parameters. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Cells
open MeasureTheory Finset
open Cyclic.Sharp.Star (Param law)
open scoped Classical
set_option autoImplicit false

def origin : Coeff 1 := ⟨∅,by simp⟩
def axis (i : Fin 4) : Coeff 1 := ⟨{i},by simp⟩

def axes : Option (Fin 4) ≃ Coeff 1 :=
  Equiv.ofBijective (fun o => Option.elim o origin axis) (by
    constructor
    · rintro (_|i) (_|j) h <;> simp [origin,axis,Subtype.ext_iff] at h ⊢
      exact h
    · intro s
      rcases (show s.val.card = 0 ∨ s.val.card = 1 by have := s.property; omega) with h|h
      · exact ⟨none,Subtype.ext (card_eq_zero.mp h).symm⟩
      · obtain ⟨i,hi⟩ := card_eq_one.mp h
        exact ⟨some i,Subtype.ext hi.symm⟩)

variable {d : ℕ}

lemma split_realMask (a : Mask 1 d) (w : Vtx) : realMask a w =
    Ext.rep (a origin) + ∑ i ∈ w, Ext.rep (a (axis i)) := by
  rw [realMask,← axes.sum_comp,Fintype.sum_option]
  change (if (∅ : Vtx) ⊆ w then Ext.rep (a origin) else 0) +
    (∑ i, if ({i} : Vtx) ⊆ w then Ext.rep (a (axis i)) else 0) = _
  simp only [empty_subset,if_true,singleton_subset_iff,sum_ite_mem,univ_inter]

def horizontal (a : Mask 1 d) : Param (Torus d) :=
  (a origin,a (axis 0),a (axis 1),a (axis 2),a (axis 3))

lemma horizontal_dir (a : Mask 1 d) (i : Fin 4) :
    Reflect.dirs (horizontal a) i = a (axis i) := by fin_cases i <;> rfl

lemma horizontal_onto (d : ℕ) : Function.Surjective (horizontal (d := d)) := by
  intro p
  let f (i : Option (Fin 4)) := Option.elim i p.1 (Reflect.dirs p)
  let a := fun i : Coeff 1 => f (axes.symm i)
  have he (i : Option (Fin 4)) : a (axes i) = f i := by simp [a]
  have h₀ : a origin = p.1 := he none
  have h₁ (i : Fin 4) : a (axis i) = Reflect.dirs p i := he (some i)
  exact ⟨a,by rw [horizontal,h₀,h₁,h₁,h₁,h₁]; rfl⟩

theorem horizontal_preserving (d : ℕ) :
    MeasurePreserving horizontal (maskMeasure 1 d) (law (haar d)) := by
  let π : Mask 1 d →+ Param (Torus d) := AddMonoidHom.mk' horizontal (by intro x y; rfl)
  have hc : Continuous π := by
    change Continuous (horizontal (d := d))
    unfold horizontal
    fun_prop
  let : BorelSpace (Torus d × Torus d) := Prod.borelSpace
  let : BorelSpace (Torus d × Torus d × Torus d) := Prod.borelSpace
  let : BorelSpace (Euclid.Four (Torus d)) := Prod.borelSpace
  let : BorelSpace (Param (Torus d)) := Prod.borelSpace
  let : MeasurableAdd (Torus d × Torus d) :=
    ⟨fun _ => (continuous_const.add continuous_id).measurable, fun _ => (continuous_id.add continuous_const).measurable⟩
  let : Measure.IsAddHaarMeasure ((haar d).prod (haar d)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure ((haar d).prod ((haar d).prod (haar d))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure ((haar d).prod ((haar d).prod ((haar d).prod (haar d)))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure ((haar d).prod ((haar d).prod ((haar d).prod ((haar d).prod (haar d))))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : BorelSpace (Mask 1 d) := Pi.borelSpace (X := fun _ : Coeff 1 => Torus d)
  let : Measure.IsAddHaarMeasure (maskMeasure 1 d) :=
    Measure.pi.isAddHaarMeasure (fun _ : Coeff 1 => haar d)
  let : Measure.IsAddHaarMeasure ((maskMeasure 1 d).map π) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ π hc (horizontal_onto d)
  let : IsProbabilityMeasure ((maskMeasure 1 d).map π) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  unfold law
  exact ⟨hc.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure
    ((maskMeasure 1 d).map π) _⟩

def discrete (d : ℕ) : Directions d ≃ Param (Z d) where
  toFun p := (p.2,p.1 0,p.1 1,p.1 2,p.1 3)
  invFun p := (Reflect.dirs p,p.1)
  left_inv p := Prod.ext (by funext i; fin_cases i <;> rfl) rfl
  right_inv _ := rfl

lemma discrete_dir (p : Directions d) (i : Fin 4) :
    Reflect.dirs (discrete d p) i = p.1 i := by fin_cases i <;> rfl

theorem discrete_preserving (d : ℕ) :
    MeasurePreserving (discrete d) Measure.count (law Measure.count) := by
  have hm : Measurable (discrete d) := measurable_of_countable _
  refine ⟨hm,Measure.ext_of_singleton (fun p => ?_)⟩
  have he : (discrete d) ⁻¹' {p} = {(discrete d).symm p} := by
    ext; exact (discrete d).eq_symm_apply.symm
  rw [Measure.map_apply hm (measurableSet_singleton _),he,Measure.count_singleton]
  rcases p with ⟨a,b,c,u,v⟩
  simp only [law,← Set.singleton_prod_singleton,Measure.prod_prod,Measure.count_singleton,mul_one]

#print axioms split_realMask
#print axioms horizontal_preserving
#print axioms discrete_preserving

end Cyclic.Sharp.Vertical.Cells
