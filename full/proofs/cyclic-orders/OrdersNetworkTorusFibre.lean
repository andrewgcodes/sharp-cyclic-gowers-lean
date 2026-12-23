import OrdersNetworkFibre
import OrdersQuotDefs

/-! Haar decomposition over an additive torus quotient. A change of
section can introduce an integral base jump. The entire preimage of the
identity coset, rather than only the real kernel, preserves its fibre law. -/

noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d e k a : ℕ} {G : Model d} {J : Model e} {K : Model k}
variable {ι : Type}

abbrev CircleLaw (ι : Type) [Fintype ι] : Measure (ι → UnitAddCircle) :=
  Measure.pi fun _ => AddCircle.haarAddCircle (T := 1)

def circleRep (z : ι → UnitAddCircle) (i : ι) := (AddCircle.equivIco 1 0 (z i)).val

lemma circleRep_meas : Measurable (circleRep (ι := ι)) :=
  measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply i))

structure TorusKernel (P : Vec d → ι → ℝ) (S : (ι → ℝ) → Vec d) (f : K.Hom G) : Prop where
  hom : ∀ x y, P (G.mul x y) = P x + P y
  sect : ∀ x, P (S x) = x
  meas : Measurable S
  lattice : ∀ x, (∀ i, ∃ n : ℤ, x i = (n:ℝ)) → integral (S x)
  ker : ∀ x, P x = 0 ↔ ∃ y, f.toFun y = x
  cont : Continuous f.toFun
  inj : Function.Injective f.onSpace

namespace TorusKernel
variable {P : Vec d → ι → ℝ} {S : (ι → ℝ) → Vec d} {f : K.Hom G}
  (h : TorusKernel P S f)

def red (P : Vec d → ι → ℝ) (x : Vec d) : ι → UnitAddCircle := fun j => (P x j : UnitAddCircle)

def shift (S : (ι → ℝ) → Vec d) (a : ι → UnitAddCircle) := S (circleRep a)

include h

lemma zero : P 0 = 0 := (h.ker _).mpr ⟨0,f.zero⟩

lemma inv (x : Vec d) : P (G.inv x) = -P x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.hom,G.inv_mul,h.zero]

lemma red_mul (x y : Vec d) : red P (G.mul x y) = red P x + red P y := by
  unfold red
  rw [h.hom]
  exact funext fun _ => AddCircle.coe_add _ _ _

lemma red_inv (x : Vec d) : red P (G.inv x) = -red P x := by
  unfold red
  rw [h.inv]
  exact funext fun _ => AddCircle.coe_neg _

lemma red_shift (a : ι → UnitAddCircle) : red P (shift S a) = a := by
  unfold red shift
  rw [h.sect]
  exact funext fun _ => AddCircle.coe_equivIco

lemma normal (u : Vec d) (y : Vec k) :
    ∃ z, G.mul (f.toFun y) u = G.mul u (f.toFun z) := by
  have he : P (f.toFun y) = 0 := (h.ker _).mpr ⟨y,rfl⟩
  let x := G.mul (G.inv u) (G.mul (f.toFun y) u)
  have hx : P x = 0 := by rw [show x = _ from rfl,h.hom,h.inv,h.hom,he,zero_add,neg_add_cancel]
  obtain ⟨z,hz⟩ := (h.ker _).mp hx
  exact ⟨z,by rw [hz];exact (G.mul_inv_cancel _ _).symm⟩

lemma on_zero {u : Vec d} (hu : red P u = 0) :
    G.project u ∈ Set.range f.onSpace := by
  have hint : integral (S (P u)) := by
    apply h.lattice
    intro i
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (congrFun hu i)
    exact ⟨n,by simpa using hn.symm⟩
  have hz : P (G.mul u (G.inv (S (P u)))) = 0 := by
    rw [h.hom,h.inv,h.sect,add_neg_cancel]
  obtain ⟨y,hy⟩ := (h.ker _).mp hz
  refine ⟨K.project y,?_⟩
  rw [Model.Hom.onSpace_project,hy]
  exact G.project_eq.mpr (G.equiv_mul (G.inv_integral hint) _).symm

theorem preserve_zero {u : Vec d} (hu : red P u = 0) :
    MeasurePreserving (G.leftAction u) f.orbitLaw f.orbitLaw := by
  refine f.orbit_invariant h.cont h.inj u ?_ (h.normal u)
  intro x
  obtain ⟨y,rfl⟩ := K.project_surjective x
  rw [Model.Hom.onSpace_project,Model.leftAction_project]
  apply h.on_zero
  have hz : P (f.toFun y) = 0 := (h.ker _).mpr ⟨_,rfl⟩
  rw [h.red_mul,hu,zero_add]
  funext j
  change (↑(P (f.toFun y) j) : UnitAddCircle) = 0
  simp [hz]

lemma shift_meas : Measurable (shift S) := h.meas.comp circleRep_meas

theorem split [Fintype ι] :
    MeasurePreserving (fun z : (ι → UnitAddCircle) × K.Space =>
      G.leftAction (shift S z.1) (f.onSpace z.2)) ((CircleLaw ι).prod K.haar) G.haar := by
  let m := CircleLaw ι
  let ν := f.orbitLaw
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (f.orbit_preserving h.cont).measurable.aemeasurable
  let A := fun z : (ι → UnitAddCircle) × G.Space => G.leftAction (shift S z.1) z.2
  have hm : Measurable A := G.action_measurable.comp
    ((h.shift_meas.comp measurable_fst).prodMk measurable_snd)
  suffices MeasurePreserving A (m.prod ν) G.haar from
    this.comp ((MeasurePreserving.id m).prod (f.orbit_preserving h.cont))
  let _ : IsProbabilityMeasure ((m.prod ν).map A) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm,G.haar_unique _ ?_⟩
  intro g
  let b := fun a => red P g + a
  let u := fun a => G.mul (G.inv (shift S (b a))) (G.mul g (shift S a))
  have hb : MeasurePreserving b m m := measurePreserving_add_left m _
  have hu (a) : red P (u a) = 0 := by
    simp only [u,h.red_mul,h.red_inv,h.red_shift,b,neg_add_cancel]
  have hmu : Measurable u := G.continuous_mul.measurable.comp
    ((G.smooth_inv.continuous.measurable.comp (h.shift_meas.comp hb.measurable)).prodMk
      (G.continuous_mul.measurable.comp (measurable_const.prodMk h.shift_meas)))
  let T := fun z : (ι → UnitAddCircle) × G.Space => (b z.1,G.leftAction (u z.1) z.2)
  have ht : MeasurePreserving T (m.prod ν) (m.prod ν) :=
    hb.skew_product (g := fun a => G.leftAction (u a))
      (G.action_measurable.comp ((hmu.comp measurable_fst).prodMk measurable_snd))
      (Filter.Eventually.of_forall fun a => (h.preserve_zero (hu a)).map_eq)
  have he : G.leftAction g ∘ A = A ∘ T := by
    funext z
    simp only [Function.comp_apply,A,T,u,← Model.action_mul,G.mul_inv_cancel]
  have hg := (G.haar_invariant g).measurable
  refine ⟨hg,?_⟩
  rw [Measure.map_map hg hm,he,← Measure.map_map hm ht.measurable,ht.map_eq]

#print axioms preserve_zero
#print axioms split
end TorusKernel
end Cyclic.Orders.Nil
end
