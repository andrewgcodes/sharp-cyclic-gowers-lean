import OrdersNetworkHaarGroup
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Uniqueness of invariant probability on a lattice quotient. Lift
a law to the real group by counting all representatives of each coset.
The multiplier between two choices of representative lies in the
lattice, so the lifted measure is left invariant. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Sampling
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma exists_rep (q : G.Space) : ∃ x ∈ cell d, G.project x = q := by
  obtain ⟨y,rfl⟩ := G.project_surjective q
  obtain ⟨x,hx,hb⟩ := G.fundamental y
  exact ⟨x,(cell_mem _).mpr hb,G.project_eq.mpr hx.symm⟩

def rep (q : G.Space) : Vec d := (G.exists_rep q).choose

lemma rep_mem (q : G.Space) : G.rep q ∈ cell d := (G.exists_rep q).choose_spec.1

@[simp] lemma project_rep (q : G.Space) : G.project (G.rep q) = q :=
  (G.exists_rep q).choose_spec.2

lemma rep_project {x : Vec d} (hx : x ∈ cell d) : G.rep (G.project x) = x :=
  G.box_unique ((cell_mem _).mp (G.rep_mem _)) ((cell_mem _).mp hx)
    (G.project_eq.mp (G.project_rep _))

theorem measurable_rep : Measurable G.rep := by
  let e : cell d → G.Space := fun x => G.project x.val
  have he : Measurable e := G.project_continuous.measurable.comp measurable_subtype_coe
  let _ : StandardBorelSpace (cell d) := (measurableSet_cell d).standardBorel
  have h : MeasurableEmbedding e := he.measurableEmbedding fun x y hxy =>
    Subtype.ext (G.box_unique ((cell_mem _).mp x.property) ((cell_mem _).mp y.property)
      (G.project_eq.mp hxy))
  let v := fun q => (⟨G.rep q,G.rep_mem q⟩ : cell d)
  have hcomp : e ∘ v = id := funext G.project_rep
  have hv : Measurable v := h.measurable_comp_iff.mp (hcomp.symm ▸ measurable_id)
  exact measurable_subtype_coe.comp hv

theorem rep_preserving : MeasurePreserving G.rep G.haar (cellMeasure d) := by
  refine ⟨G.measurable_rep,?_⟩
  rw [haar,Measure.map_map G.measurable_rep G.project_continuous.measurable]
  have h : G.rep ∘ G.project =ᵐ[cellMeasure d] id := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_cell d)] with x hx
    exact G.rep_project hx
  rw [Measure.map_congr h,Measure.map_id]

namespace LiftLaw

def join (z : G.Space × G.lattice) : G.Point := G.ofVec (G.rep z.1) * z.2.val

lemma project_join (z : G.Space × G.lattice) : QuotientGroup.mk (join G z) = z.1 :=
  (QuotientGroup.mk_mul_of_mem _ z.2.property).trans (G.project_rep _)

lemma embedding : MeasurableEmbedding (join G) := by
  have ho : Measurable G.ofVec := measurable_id
  have hm : Measurable (join G) :=
    (ho.comp (G.measurable_rep.comp measurable_fst)).mul (measurable_subtype_coe.comp measurable_snd)
  apply hm.measurableEmbedding
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  have hxy : x = y := (project_join G (x,a)).symm.trans
    ((congrArg QuotientGroup.mk he).trans (project_join G (y,b)))
  subst y
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))

def adjust (u : Vec d) (x : G.Space) : G.lattice :=
  ⟨(G.ofVec (G.rep (G.leftAction u x)))⁻¹ * (G.ofVec u * G.ofVec (G.rep x)),by
    apply QuotientGroup.eq.mp
    change G.project (G.rep (G.leftAction u x)) = G.leftAction u (G.project (G.rep x))
    rw [project_rep,project_rep]⟩

lemma adjust_meas (u : Vec d) : Measurable (adjust G u) := by
  have ho : Measurable G.ofVec := measurable_id
  have hr := ho.comp G.measurable_rep
  exact ((hr.comp (G.continuous_leftAction u).measurable).inv.mul
    (measurable_const.mul hr)).subtype_mk

def realLaw (μ : Measure G.Space) : Measure G.Point :=
  (μ.prod (Measure.count (α := G.lattice))).map (join G)

instance sigma (μ : Measure G.Space) [IsProbabilityMeasure μ] : SigmaFinite (realLaw G μ) :=
  (embedding G).sigmaFinite_map

lemma realLaw_invariant (μ : Measure G.Space) [IsProbabilityMeasure μ]
    (h : ∀ u, MeasurePreserving (G.leftAction u) μ μ) :
    (realLaw G μ).IsMulLeftInvariant := by
  constructor
  intro g
  let u := G.ofVec.symm g
  let f := fun x a => adjust G u x * a
  have hm : Measurable (Function.uncurry f) :=
    ((adjust_meas G u).comp measurable_fst).mul measurable_snd
  let c := Measure.count (α := G.lattice)
  let T := fun z : G.Space × G.lattice => (G.leftAction u z.1, f z.1 z.2)
  have ht : MeasurePreserving T (μ.prod c) (μ.prod c) :=
    (h u).skew_product hm (Filter.Eventually.of_forall fun x =>
      (measurePreserving_mul_left c (adjust G u x)).map_eq)
  have he : (fun x => g*x) ∘ join G = join G ∘ T := by
    funext z
    simp only [Function.comp_apply,join,T,f,Subgroup.coe_mul,adjust]
    rw [← mul_assoc _ _ z.2.val,← mul_assoc _ _ z.2.val,mul_inv_cancel_left]
    rfl
  have hg : Measurable (fun x => g*x) := measurable_const.mul measurable_id
  rw [realLaw,Measure.map_map hg (embedding G).measurable,he,
    ← Measure.map_map (embedding G).measurable ht.measurable,ht.map_eq]

lemma on_base (μ : Measure G.Space) (S : Set G.Space) :
    realLaw G μ (join G '' (S ×ˢ ({1} : Set G.lattice))) = μ S := by
  rw [realLaw,(embedding G).map_apply,Set.preimage_image_eq _ (embedding G).injective,
    Measure.prod_prod,Measure.count_singleton,mul_one]

end LiftLaw

open LiftLaw in
theorem haar_unique (μ : Measure G.Space) [IsProbabilityMeasure μ]
    (h : ∀ u, MeasurePreserving (G.leftAction u) μ μ) : μ = G.haar := by
  let _ := realLaw_invariant G μ h
  let _ := realLaw_invariant G G.haar G.haar_invariant
  let S := join G '' (Set.univ ×ˢ ({1} : Set G.lattice))
  have hm : realLaw G μ S = 1 := (on_base G μ _).trans measure_univ
  have hh : realLaw G G.haar S = 1 := (on_base G G.haar _).trans measure_univ
  have he := measure_eq_div_smul (realLaw G μ) (realLaw G G.haar)
    (hh.trans_ne one_ne_zero) (hh.trans_ne ENNReal.one_ne_top)
  rw [hm,hh,div_one,one_smul] at he
  ext E _
  rw [← on_base G μ E,he,on_base]

#print axioms measurable_rep
#print axioms rep_preserving
#print axioms haar_unique
end Cyclic.Orders.Nil.Model
end
