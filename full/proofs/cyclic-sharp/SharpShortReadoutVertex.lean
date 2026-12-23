import SharpShortReadoutCell

/-! In the four-cube coefficient chart the constant terms are
independent uniform coordinates. Holding the other terms fixed at a
vertex translates that constant vector by a fixed real vector. -/
noncomputable section
namespace Cyclic.Sharp.Regular
open MeasureTheory Coord Coord.Sampling Finset
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

namespace Shift

def emptyTerm (i : Fin d) : Terms 4 (G.w i) := ⟨∅,by simp⟩
def anchor (i : Fin d) : Fin (dim G 4) := key G 4 i (emptyTerm G i)

lemma anchor_injective : Function.Injective (anchor G) := by
  intro i j h
  have he := congrArg (order G 4) h
  rw [anchor,anchor,order_key,order_key] at he
  exact congrArg Sigma.fst he

abbrev Other := {k : Fin (dim G 4) // k ∉ Set.range (anchor G)}
abbrev Rest := Other G → ℝ
abbrev restMeasure : Measure (Rest G) :=
  Measure.pi (fun _ : Other G => volume.restrict (Set.Ico (0:ℝ) 1))

instance rest_prob : IsProbabilityMeasure (restMeasure G) where
  measure_univ := by
    rw [restMeasure,Measure.pi_univ]
    simp

def perm : (Fin d ⊕ Other G) ≃ Fin (dim G 4) :=
  ((Equiv.ofInjective (anchor G) (anchor_injective G)).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range (anchor G)))

def combine (z : Vec d × Rest G) : Vec (dim G 4) :=
  fun k => Sum.elim z.1 z.2 ((perm G).symm k)

theorem combine_preserving : MeasurePreserving (combine G)
    ((cellMeasure d).prod (restMeasure G)) (cellMeasure (dim G 4)) := by
  rw [cellMeasure_eq,cellMeasure_eq]
  let ν := volume.restrict (Set.Ico (0:ℝ) 1)
  exact (measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν) (perm G)
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id ν)).comp
    (measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Fin d ⊕ Other G => ℝ) (fun _ => ν))

lemma combine_anchor (x : Vec d) (z : Rest G) (i : Fin d) :
    combine G (x,z) (anchor G i) = x i := by
  change Sum.elim x z ((perm G).symm (perm G (Sum.inl i))) = x i
  rw [Equiv.symm_apply_apply]
  rfl

lemma combine_remaining (x : Vec d) (z : Rest G) {k : Fin (dim G 4)}
    (hk : k ∉ Set.range (anchor G)) : combine G (x,z) k = z ⟨k,hk⟩ := by
  change Sum.elim x z ((perm G).symm (perm G (Sum.inr ⟨k,hk⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma combine_split (x : Vec d) (z : Rest G) :
    combine G (x,z) = combine G (x,0) + combine G (0,z) := by
  funext k
  rw [Pi.add_apply]
  by_cases hk : k ∈ Set.range (anchor G)
  · obtain ⟨i,rfl⟩ := hk
    rw [combine_anchor,combine_anchor,combine_anchor,Pi.zero_apply,add_zero]
  · rw [combine_remaining G _ _ hk,combine_remaining G _ _ hk,combine_remaining G _ _ hk,
      Pi.zero_apply,zero_add]

lemma decode_constant (x : Vec d) (v : Vertex 4) :
    decode G 4 (combine G (x,0)) v = x := by
  funext i
  rw [decode,sum_eq_single_of_mem (emptyTerm G i) (mem_univ _)]
  · change combine G (x,0) (anchor G i) * Coord.mono ∅ v = x i
    rw [combine_anchor,Coord.mono,if_pos (empty_subset _),mul_one]
  · intro s _ hs
    have hk : key G 4 i s ∉ Set.range (anchor G) := by
      rintro ⟨j,h⟩
      have he := congrArg (order G 4) h
      rw [anchor,order_key,order_key] at he
      have hj : j = i := congrArg Sigma.fst he
      subst j
      exact hs (Sigma.mk.inj he).2.symm.eq
    rw [combine_remaining G _ _ hk,Pi.zero_apply,zero_mul]

theorem marginal (v : Vertex 4) :
    MeasurePreserving (fun x => G.fourChart x v) (cellMeasure (dim G 4)) G.haar := by
  let f (z : Rest G) (x : Vec d) := G.fourChart (combine G (x,z)) v
  have hp : MeasurePreserving (fun p : Rest G × Vec d => combine G (p.2,p.1))
      ((restMeasure G).prod (cellMeasure d)) (cellMeasure (dim G 4)) :=
    (combine_preserving G).comp Measure.measurePreserving_swap
  have hm : Measurable (fun x => G.fourChart x v) :=
    (measurable_pi_apply v).comp G.continuous_fourChart.measurable
  have hf : Measurable (Function.uncurry f) := hm.comp hp.measurable
  have h (z) : Measure.map (f z) (cellMeasure d) = G.haar := by
    have hh : f z = fun x => G.project (x + decode G 4 (combine G (0,z)) v) := by
      funext x
      rw [show f z x = G.project (decode G 4 (combine G (x,z)) v) from rfl,
        combine_split,decode_add,decode_constant]
    rw [hh]
    exact (project_add G _).map_eq
  have hj := (MeasurePreserving.id (restMeasure G)).skew_product hf
    (Filter.Eventually.of_forall h)
  have hk : MeasurePreserving (Function.uncurry f) ((restMeasure G).prod (cellMeasure d))
      G.haar := measurePreserving_snd.comp hj
  refine ⟨hm,?_⟩
  rw [← hp.map_eq,Measure.map_map hm hp.measurable]
  exact hk.map_eq

end Shift

theorem vertex_preserving (w : Vertex 4) :
    MeasurePreserving (fun q : Vertex 4 → G.Space => q w) G.haarFour G.haar := by
  refine ⟨measurable_pi_apply w,?_⟩
  rw [← G.fourChart_preserving.map_eq,Measure.map_map (measurable_pi_apply w)
    G.fourChart_preserving.measurable]
  exact (Shift.marginal G w).map_eq

#print axioms Shift.decode_constant
#print axioms vertex_preserving
end Cyclic.Sharp.Regular
end
