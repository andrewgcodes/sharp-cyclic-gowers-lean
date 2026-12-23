import SharpShortThickDefs
import SharpShortRestriction

/-! Rearranging the four independent cube parameters into horizontal
and vertical blocks, both for the discrete extension and for the joint
torus. The initial change of coordinates is measure-theoretic; it
does not claim that the extension splits as a group. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open Finset MeasureTheory
open scoped Classical ENNReal
set_option autoImplicit false

section
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]

lemma shuffle (μ : Measure A) (ν : Measure B) (σ : Measure C) (τ : Measure D)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite σ] [SigmaFinite τ] :
    MeasurePreserving (fun z : (A × B) × C × D => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (σ.prod τ)) ((μ.prod σ).prod (ν.prod τ)) := by
  have h : MeasurePreserving (fun z : B × C × D => (z.2.1,z.1,z.2.2))
      (ν.prod (σ.prod τ)) (σ.prod (ν.prod τ)) :=
    (measurePreserving_prodAssoc σ ν τ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id τ)).comp
        (measurePreserving_prodAssoc ν σ τ).symm)
  exact (measurePreserving_prodAssoc μ σ (ν.prod τ)).symm.comp
    (((MeasurePreserving.id μ).prod h).comp (measurePreserving_prodAssoc μ ν (σ.prod τ)))

def combine (f : A × B → C) (q : Params A × Params B) : Params C :=
  (fun i => f (q.1.1 i,q.2.1 i),f (q.1.2,q.2.2))

theorem combine_preserving {μ : Measure A} {ν : Measure B} {σ : Measure C}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite σ] {f : A × B → C}
    (hf : MeasurePreserving f (μ.prod ν) σ) :
    MeasurePreserving (combine f) ((paramMeasure μ).prod (paramMeasure ν)) (paramMeasure σ) := by
  let α := Measure.pi (fun _ : Fin 3 => μ)
  let β := Measure.pi (fun _ : Fin 3 => ν)
  have h : MeasurePreserving (fun z : (Fin 3 → A) × (Fin 3 → B) => fun i => f (z.1 i,z.2 i))
      (α.prod β) (Measure.pi (fun _ : Fin 3 => σ)) :=
    (measurePreserving_pi _ _ (fun _ : Fin 3 => hf)).comp
      (measurePreserving_arrowProdEquivProdArrow A B (Fin 3) (fun _ => μ) (fun _ => ν)).symm
  exact (h.prod hf).comp (shuffle α μ β ν)

lemma param_count (A : Type) [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] :
    paramMeasure (Measure.count (α := A)) = Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [← Set.singleton_prod_singleton,paramMeasure,Measure.prod_prod,Measure.pi_singleton]
  simp [Set.singleton_prod_singleton]

lemma integral_comp {μ : Measure A} {ν : Measure B} {f : A → B}
    (h : MeasurePreserving f μ ν) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : B → E} (hg : Integrable g ν) :
    (∫ x, g x ∂ν) = ∫ y, g (f y) ∂μ := by
  rw [← h.map_eq] at hg ⊢
  exact integral_map h.aemeasurable hg.aestronglyMeasurable

end

variable {d m : ℕ}

def pair (d m : ℕ) (z : Torus d × Torus m) : Torus (d+m) :=
  Fin.append z.1 z.2

theorem pair_preserving (d m : ℕ) :
    MeasurePreserving (pair d m) ((haar d).prod (haar m)) (haar (d+m)) := by
  let ν := AddCircle.haarAddCircle (T := 1)
  have h := (measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν)
    (finSumFinEquiv (m := d) (n := m)) (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)).comp
    (measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Fin d ⊕ Fin m => UnitAddCircle) (fun _ => ν))
  convert h using 1
  funext ⟨x,y⟩ i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pair,Fin.append_left]
    change x j = (Sum.elim x y) (finSumFinEquiv.symm (Fin.castAdd m j))
    rw [← finSumFinEquiv_apply_left,Equiv.symm_apply_apply]
    rfl
  · rw [pair,Fin.append_right]
    change y j = (Sum.elim x y) (finSumFinEquiv.symm (Fin.natAdd d j))
    rw [← finSumFinEquiv_apply_right,Equiv.symm_apply_apply]
    rfl

lemma paired_cubes (d m : ℕ) :
    MeasurePreserving (combine (pair d m)) ((cubeMeasure 3 d).prod (cubeMeasure 3 m))
      (cubeMeasure 3 (d+m)) := combine_preserving (pair_preserving d m)

def params (M : Matrix (Fin m) (Fin d) ℤ) :=
  combine (fun u : Torus d × Z m => Ext.mk M u.1 u.2)

theorem params_preserving (M : Matrix (Fin m) (Fin d) ℤ) :
    MeasurePreserving (params M) ((cubeMeasure 3 d).prod Measure.count)
      (paramMeasure (Ext.μ M)) := by
  have h := combine_preserving (Ext.measurePreserving_mk M)
  rw [param_count] at h
  exact h

theorem event_measurable {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    (hD : MeasurableSet D) : MeasurableSet (event D) := by
  unfold event
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro w
  have h : Measurable (fun q : Params (Ext M) => Gowers.vertex q.1 q.2 w) :=
    measurable_snd.add (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst))
  exact h hD

def sectionSet {M : Matrix (Fin m) (Fin d) ℤ} (D : Set (Ext M)) (q : CubeArgs 3 d) :=
  {u : Params (Z m) | params M (q,u) ∈ event D}

theorem count_eq {M : Matrix (Fin m) (Fin d) ℤ} {D : Set (Ext M)}
    (hD : MeasurableSet D) (hc : 0 < count M D) :
    Integrable (fun q => Measure.count.real (sectionSet D q)) (cubeMeasure 3 d) ∧
    count M D = ∫ q, Measure.count.real (sectionSet D q) ∂cubeMeasure 3 d := by
  have he := event_measurable hD
  have hp := params_preserving M
  have hfin : ((cubeMeasure 3 d).prod Measure.count) ((params M) ⁻¹' event D) ≠ ⊤ := by
    rw [hp.measure_preimage he.nullMeasurableSet]
    intro hh
    rw [count,Measure.real_def,hh,ENNReal.toReal_top] at hc
    exact hc.false
  obtain ⟨hi,ht⟩ := Restriction.fibre_integral (hp.measurable he) hfin
  rw [hp.measureReal_preimage he.nullMeasurableSet] at ht
  exact ⟨hi,ht.symm⟩

#print axioms pair_preserving
#print axioms params_preserving
#print axioms count_eq
end Cyclic.Sharp.Thick
end
