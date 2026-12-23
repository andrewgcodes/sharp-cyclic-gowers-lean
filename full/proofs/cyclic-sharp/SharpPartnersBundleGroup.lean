import SharpPartnersBundleDefs

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Bundle
variable {k r n : ℕ} {G : Type} [AddCommGroup G] {τ : Z k →+ G}

variable [MeasurableSpace G]

def coords (τ : Z k →+ G) : Bundle τ ≃ᵐ Torus k × G where
  toFun x := (x.base,x.label)
  invFun u := mk τ u.1 u.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_base τ).prodMk (measurable_label τ)
  measurable_invFun := measurable_fst.prodMk measurable_snd

lemma mk_meas {α : Type*} [MeasurableSpace α] {f : α → Torus k} {g : α → G}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun t => mk τ (f t) (g t)) :=
  hf.prodMk hg

variable (τ)

@[fun_prop] lemma measurable_sectionRep : Measurable (sectionRep (τ := τ)) :=
  ((Ext.measurable_rep k).comp (measurable_base τ)).prodMk (measurable_label τ)

lemma measurePreserving_coords (m : Measure G) :
    MeasurePreserving (coords τ) (μ τ m) ((haar k).prod m) := MeasurePreserving.id _

lemma measurePreserving_mk (m : Measure G) :
    MeasurePreserving (fun z => mk τ z.1 z.2) ((haar k).prod m) (μ τ m) := MeasurePreserving.id _

variable [MeasurableAdd₂ G] [MeasurableNeg G]

@[fun_prop] lemma measurable_lift : Measurable (lift τ) :=
  mk_meas ((Ext.measurable_torus k).comp measurable_fst)
    (measurable_snd.sub ((measurable_of_countable τ).comp
      ((Ext.measurable_floorTuple k).comp measurable_fst)))

instance : MeasurableAdd₂ (Bundle τ) where
  measurable_add := by
    have ha := measurable_base τ
    have hb := measurable_label τ
    exact mk_meas (τ := τ) ((ha.comp measurable_fst).add (ha.comp measurable_snd))
      (((hb.comp measurable_fst).add (hb.comp measurable_snd)).sub
        ((measurable_of_countable τ).comp
          (Ext.carry_meas (ha.comp measurable_fst) (ha.comp measurable_snd))))

instance : MeasurableNeg (Bundle τ) where
  measurable_neg := by
    have ha := measurable_base τ
    exact mk_meas (τ := τ) ha.neg ((measurable_label τ).neg.add
      ((measurable_of_countable τ).comp (Ext.carry_meas ha.neg ha)))

variable (m : Measure G) [SFinite m] [m.IsAddLeftInvariant]

theorem translate (x : Bundle τ) :
    MeasurePreserving (fun y => x+y) (μ τ m) (μ τ m) := by
  let f := fun a b => x.label+b-τ (Ext.carry x.base a)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.add measurable_snd).sub ((measurable_of_countable τ).comp
      (Ext.carry_meas measurable_const measurable_fst))
  have he (a : Torus k) : m.map (f a) = m := by
    have h : f a = fun b => (x.label-τ (Ext.carry x.base a))+b := by funext b; unfold f; abel
    rw [h]
    exact (measurePreserving_add_left m _).map_eq
  exact (measurePreserving_add_left (haar k) x.base).skew_product hf (ae_of_all _ he)

instance : Measure.IsAddLeftInvariant (μ τ m) := ⟨fun x => (translate τ m x).map_eq⟩

theorem negate [m.IsNegInvariant] :
    MeasurePreserving Neg.neg (μ τ m) (μ τ m) := by
  let f := fun (a : Torus k) (b : G) => -b+τ (Ext.carry (-a) a)
  have hf : Measurable (Function.uncurry f) :=
    measurable_snd.neg.add ((measurable_of_countable τ).comp
      (Ext.carry_meas measurable_fst.neg measurable_fst))
  have he (a : Torus k) : m.map (f a) = m :=
    ((measurePreserving_add_right m (τ (Ext.carry (-a) a))).comp
      (Measure.measurePreserving_neg m)).map_eq
  let _ : Measure.IsNegInvariant (haar k) :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  exact (Measure.measurePreserving_neg (haar k)).skew_product hf (ae_of_all _ he)

instance [m.IsNegInvariant] : Measure.IsNegInvariant (μ τ m) := ⟨(negate τ m).map_eq⟩

omit [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant] in
theorem integral {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Bundle τ → X} (hf : Integrable f (μ τ m)) :
    (∫ x, f x ∂μ τ m) = ∫ a, ∫ b, f (mk τ a b) ∂m ∂haar k :=
  integral_prod (fun z => f (mk τ z.1 z.2)) hf

#print axioms measurable_lift
#print axioms translate
#print axioms negate

end Bundle
end Cyclic.Sharp
end
