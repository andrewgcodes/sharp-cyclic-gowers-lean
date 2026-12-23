import SharpPartnersReflectDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

def bits (v : Vtx) : Star.Vertex :=
  (decide (0 ∈ v),decide (1 ∈ v),decide (2 ∈ v),decide (3 ∈ v))

def toStar : Vtx ≃ Star.Vertex := by
  apply Equiv.ofBijective bits
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Star.card_vertex,Fintype.card_finset,Fintype.card_fin]; decide⟩
  intro x y he
  simp only [bits,Prod.mk.injEq,decide_eq_decide] at he
  ext i
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

variable {G : Type} [AddCommGroup G]

lemma point_eq (z : Param G) (v : Vtx) : vertex z v = Star.point (toStar v) z := by
  have h := sum_filter (s := univ) (fun i => i ∈ v) (dirs z)
  rw [filter_mem_eq_inter,univ_inter,Fin.sum_univ_four] at h
  rw [vertex,Gowers.vertex,h,show toStar v = bits v from rfl]
  simp [Star.point,bits,dirs,add_assoc]

omit [AddCommGroup G] in
lemma Masked.off {p : G → ℝ} [MeasurableSpace G] {F : Family G} (h : Masked p F)
    (i : Fin 4) : Masked p (off F i) :=
  ⟨fun _ => h.meas _,fun _ => h.bound _⟩

omit [AddCommGroup G] in
lemma Masked.onFace {p : G → ℝ} [MeasurableSpace G] {F : Family G} (h : Masked p F)
    (i : Fin 4) : Masked p (onFace F i) :=
  ⟨fun _ => h.meas _,fun _ => h.bound _⟩

variable [MeasurableSpace G] {p : G → ℝ} {T : Param G → ℂ} {F : Family G}

lemma integrand_norm (hT : Phase T) (F : Family G) (z : Param G) :
    ‖integrand T F z‖ = ∏ v, ‖F v (vertex z v)‖ := by
  simp only [integrand,norm_mul,hT.unit,one_mul,Gowers.cube,norm_prod,Gowers.norm_twist,vertex]

lemma integrand_bound (hT : Phase T) (hp : ∀ x, 0 ≤ p x) (hF : Masked p F)
    (z : Param G) : ‖integrand T F z‖ ≤ Star.bound p z := by
  rw [integrand_norm hT,Star.bound_formula hp]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun v _ => hF.bound v (vertex z v))).trans_eq ?_
  simp_rw [point_eq]
  exact toStar.prod_comp (fun j => (p (Star.point j z))^(5/16:ℝ))

variable [MeasurableAdd₂ G]

omit [AddCommGroup G] [MeasurableAdd₂ G] in
lemma measurable_dir (i : Fin 4) : Measurable (fun z : Param G => dirs z i) := by
  fin_cases i <;> simp [dirs] <;> fun_prop

lemma measurable_vertex (v : Vtx) : Measurable (fun z : Param G => vertex z v) :=
  measurable_fst.add (v.measurable_fun_sum (fun i _ => measurable_dir i))

lemma integrand_measurable (hT : Phase T) (hF : Masked p F) :
    Measurable (integrand T F) := by
  apply hT.meas.mul
  apply Finset.measurable_fun_prod
  intro v _
  unfold Gowers.twist
  split
  · exact (hF.meas v).comp (measurable_vertex v)
  · exact Complex.continuous_conj.measurable.comp ((hF.meas v).comp (measurable_vertex v))

variable [MeasurableNeg G] {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]

lemma integrand_integrable (hT : Phase T) (hp : Star.Base m p) (hF : Masked p F) :
    Integrable (integrand T F) (law m) :=
  (Star.integral_le_one hp hp.bound_ok).1.mono'
    (integrand_measurable hT hF).aestronglyMeasurable (ae_of_all _ (integrand_bound hT hp.nn hF))

lemma mixed_unit (hT : Phase T) (hp : Star.Base m p) (hF : Masked p F) :
    ‖mixed m T F‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (integrand_integrable hT hp hF).norm
    (Star.integral_le_one hp hp.bound_ok).1 (integrand_bound hT hp.nn hF)).trans
      (Star.integral_le_one hp hp.bound_ok).2

#print axioms integrand_integrable
#print axioms mixed_unit

end Cyclic.Sharp.Reflect
end
