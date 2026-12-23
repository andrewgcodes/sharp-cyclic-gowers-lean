import SharpDescentBalanceCycle
import SharpDescentBalanceCompact

/-! The projection onto coordinates of lower weight carries one
fundamental-cell law onto the next. The zero mode is constant on each
fibre and therefore factors through the compact quotient. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord MeasureTheory Vertical UnitAddTorus
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {k : ℕ}

lemma level_lift (G : Model d) (k : ℕ) (x : Vec (count G k)) :
    G.level k (lift G k x) := fun i hi => lift_off G x (i := i) hi.ne

lemma top_left (hd : degree G k) (b : Vec (count G k)) (x : Vec d) :
    G.mul (lift G k b) x = lift G k b + x := by
  funext i
  exact G.mul_low (level_lift G k b) (G.level_one x) i (Nat.lt_succ_of_le (hd i))

lemma top_right (hd : degree G k) (x : Vec d) (b : Vec (count G k)) :
    G.mul x (lift G k b) = x + lift G k b := by
  funext i
  exact G.mul_low (G.level_one x) (level_lift G k b) i (by have := hd i; omega)

lemma Pure.zero_agree {F : Regular.Readout G} (h : Pure G k 0 F) (hd : degree G k)
    {x y : Vec d} (he : G.Agree k x y) : F (G.project x) = F (G.project y) := by
  have hx : lift G k (part G k (x-y)) + y = x := by
    funext i
    rw [Pi.add_apply,lift_part]
    rcases (hd i).eq_or_lt with h'|h'
    · rw [if_pos h',Pi.sub_apply,sub_add_cancel]
    · rw [if_neg h'.ne,zero_add,he i h']
  have hh := h (part G k (x-y)) (G.project y)
  rw [Model.leftAction_project,top_left hd,hx,mFourier_zero,ContinuousMap.one_apply,one_mul] at hh
  exact hh

namespace Trunc

lemma drop_preserving (G : Model d) (k : ℕ) :
    MeasurePreserving (drop G k) (cellMeasure d) (cellMeasure (dim G k)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ico (0:ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let p := fun i : Fin d => G.w i < k
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin d => μ) p
  have hr := measurePreserving_arrowCongr' (fun _ : Low G k => μ)
    (fun _ : Fin (dim G k) => μ) (order G k).toEquiv.symm (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)
  rw [cellMeasure_eq,cellMeasure_eq]
  exact hr.comp (measurePreserving_fst.comp h)

lemma pad_equiv (hd : degree G k) {F : Regular.Readout G} (h : Pure G k 0 F)
    {x y : Vec (dim G k)} (he : (model G k).EquivMod x y) :
    F (G.project (pad G k x)) = F (G.project (pad G k y)) := by
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp he
  have hl := G.project_eq.mpr (G.equiv_mul (pad_integral G k ha) (pad G k x))
  rw [hl]
  apply h.zero_agree hd
  change G.Agree k _ (pad G k (drop G k _))
  exact fun i hi => (pad_drop G k _ i hi).symm

def descend (hd : degree G k) (F : Regular.Readout G) (h : Pure G k 0 F) :
    Regular.Readout (model G k) where
  toFun := Quotient.lift (fun x : (model G k).Point =>
    F (G.project (pad G k ((model G k).ofVec.symm x))))
    (fun _ _ he => pad_equiv hd h (QuotientGroup.leftRel_apply.mp he))
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk (model G k).lattice).continuous_iff.mpr
    exact F.continuous.comp (G.project_continuous.comp (pad_continuous G k))

lemma descend_eq (hd : degree G k) (F : Regular.Readout G) (h : Pure G k 0 F)
    (x : Vec d) : descend hd F h ((model G k).project (drop G k x)) = F (G.project x) :=
  h.zero_agree hd (pad_drop G k x)

lemma descend_haar (hd : degree G k) (F : Regular.Readout G) (h : Pure G k 0 F) :
    (∫ y, descend hd F h y ∂(model G k).haar) = ∫ y, F y ∂G.haar := by
  have hp := (model G k).project_preserving.comp (drop_preserving G k)
  have hF := G.project_preserving
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (descend hd F h).continuous.aestronglyMeasurable,
    ← hF.map_eq,integral_map hF.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (descend_eq hd F h))

lemma descend_mean (hd : degree G k) (F : Regular.Readout G) (h : Pure G k 0 F)
    {p : ℕ} [NeZero p] (g : Cycle G p) :
    (cycle G k g).mean (descend hd F h) = g.mean F :=
  Finset.expect_congr rfl (fun _ _ => descend_eq hd F h _)

theorem zero_mode (hd : degree G k) (hlo : DegreeDistributed (k-1))
    {F : Regular.Readout G} (h : Pure G k 0 F) : Accurate F := by
  intro ε hε
  obtain ⟨T,P,ht⟩ := hlo _ (model_degree G k) (descend hd F h) ε hε
  refine ⟨T.image (test G k),P,?_⟩
  intro p _ hp hP g hg
  have hh := ht p hp hP (cycle G k g) (avoid G k T g hg)
  rwa [descend_mean,descend_haar] at hh

#print axioms drop_preserving
#print axioms descend_haar
#print axioms zero_mode

end Trunc
end Cyclic.Sharp.Balance
