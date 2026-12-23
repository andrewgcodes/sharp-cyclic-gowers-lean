import SharpNetworkTransportDefs

/-! The entire reflected cube, including its phase and a restriction at
the base point, is functorial for measure-preserving additive equivalences. -/

noncomputable section
namespace Cyclic.Sharp.Thick.Transport
open Finset MeasureTheory Split Ext
open scoped Classical Matrix ENNReal
set_option autoImplicit false
variable {d m r s : ℕ} {M N : Matrix (Fin m) (Fin d) ℤ}

open Cyclic.Sharp.Star (Param law)
open Reflect (dirs others same integrand mixed Phase)
open Euclid (Four)

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    {a : Measure X} {b : Measure Y} [SFinite a]
    (e : X ≃+ Y) (ha : MeasurePreserving e a b) (hb : MeasurePreserving e.symm b a)

def args (z : Param X) : Param Y :=
  (e z.1,e z.2.1,e z.2.2.1,e z.2.2.2.1,e z.2.2.2.2)

def quad (z : Four X) : Four Y := (e z.1,e z.2.1,e z.2.2.1,e z.2.2.2)

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma dirs_args (z : Param X) (i : Fin 4) : dirs (args e z) i = e (dirs z i) := by
  fin_cases i <;> rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma quad_others (z : Param X) (i : Fin 4) (w : X) :
    quad e (w,others i z) = (e w,others i (args e z)) := by
  simp only [quad,others,dirs_args]

include ha in
lemma preserve_args : MeasurePreserving (args e) (law a) (law b) :=
  ha.prod (ha.prod (ha.prod (ha.prod ha)))

include ha in
lemma phase {T : Param Y → ℂ} (h : Phase T) : Phase (T ∘ args e) := by
  refine ⟨h.meas.comp (preserve_args e ha).measurable,fun z => h.unit _,?_⟩
  intro i
  obtain ⟨t,hm,hu,hs⟩ := h.split i
  have hq : Measurable (quad e) := (ha.measurable.comp measurable_fst).prodMk
    ((ha.measurable.comp measurable_snd.fst).prodMk
      ((ha.measurable.comp measurable_snd.snd.fst).prodMk
        (ha.measurable.comp measurable_snd.snd.snd)))
  refine ⟨t ∘ quad e,hm.comp hq,fun _ => hu _,?_⟩
  intro z
  simp only [Function.comp_apply,hs,quad_others,map_add,dirs_args]
  rfl

omit [SFinite a] in
include ha hb in
lemma base {f : Y → ℂ} (h : Star.Base b (Star.square f)) :
    Star.Base a (Star.square (f ∘ e)) := by
  let q : X ≃ᵐ Y := ⟨e.toEquiv,ha.measurable,hb.measurable⟩
  have hq : MeasurePreserving q a b := ha
  exact ⟨h.meas.comp ha.measurable,fun _ => h.nn _,
    ha.integrable_comp_of_integrable h.integrable,
    (hq.integral_comp' (Star.square f)).trans_le h.subprob⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma integrand_comp (f : Y → ℂ) (T : Param Y → ℂ) :
    integrand (T ∘ args e) (same (f ∘ e)) = integrand T (same f) ∘ args e := by
  funext z
  simp only [integrand,same,Function.comp_apply,Gowers.cube,Gowers.vertex,dirs_args,map_add,
    map_sum]
  rfl

include ha hb in
lemma mixed_comp (f : Y → ℂ) (T : Param Y → ℂ) :
    mixed a (T ∘ args e) (same (f ∘ e)) = mixed b T (same f) := by
  let q : X ≃ᵐ Y := ⟨e.toEquiv,ha.measurable,hb.measurable⟩
  let Q := q.prodCongr (q.prodCongr (q.prodCongr (q.prodCongr q)))
  have hq : MeasurePreserving Q (law a) (law b) := preserve_args e ha
  rw [mixed,integrand_comp]
  exact hq.integral_comp' _

include ha hb in
lemma signed_comp (f : Y → ℂ) (T : Param Y → ℂ) {B : Set X} (hB : MeasurableSet B) :
    Star.signed a (integrand (T ∘ args e) (same (f ∘ e))) B =
      Star.signed b (integrand T (same f)) (e.symm ⁻¹' B) := by
  let q : X ≃ᵐ Y := ⟨e.toEquiv,ha.measurable,hb.measurable⟩
  let Q := q.prodCongr (q.prodCongr (q.prodCongr (q.prodCongr q)))
  have hq : MeasurePreserving Q (law a) (law b) := preserve_args e ha
  have hs : MeasurableSet (Prod.fst ⁻¹' (e.symm ⁻¹' B) : Set (Param Y)) :=
    measurable_fst (hb.measurable hB)
  have hp : Q ⁻¹' (Prod.fst ⁻¹' (e.symm ⁻¹' B)) = Prod.fst ⁻¹' B := by
    ext z
    change e.symm (e z.1) ∈ B ↔ z.1 ∈ B
    rw [e.symm_apply_apply]
  have ht := hq.restrict_preimage hs
  rw [hp] at ht
  rw [Star.signed,integrand_comp]
  exact congrArg Complex.re (ht.integral_comp' _)

#print axioms phase
#print axioms base
#print axioms mixed_comp
#print axioms signed_comp
end Cyclic.Sharp.Thick.Transport
end
