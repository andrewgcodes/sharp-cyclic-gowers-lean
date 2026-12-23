import OrdersNetworkHaarDefs
import SharpCoordHaarVolume
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Right lattice translates of the unit cell and their left translates
are fundamental domains for the same action. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

lemma agree_lower {x y : Vec d} (i : Fin d) (h : ∀ j, j < i → x j = y j) :
    G.Agree (G.w i) x y :=
  fun j hj => h j (lt_of_not_ge (fun hij => hj.not_ge (G.sorted hij)))

theorem volume_left (g : Vec d) : MeasurePreserving (G.mul g) volume volume := by
  refine Coord.preserving_triangular _ (G.continuous_mul.comp
    (continuous_const.prodMk continuous_id)).measurable ?_
  intro i x y h
  have e := G.cross_congr (G.law i) (x := g) (x' := g) (fun _ _ => rfl)
    (G.agree_lower i h)
  linarith

theorem volume_right (g : Vec d) : MeasurePreserving (fun x => G.mul x g) volume volume := by
  refine Coord.preserving_triangular _ (G.continuous_mul.comp
    (continuous_id.prodMk continuous_const)).measurable ?_
  intro i x y h
  have e := G.cross_congr (G.law i) (y := g) (y' := g)
    (G.agree_lower i h) (fun _ _ => rfl)
  linarith

#print axioms volume_left
#print axioms volume_right

instance pointMeasurable : MeasurableSpace G.Point := inferInstanceAs (MeasurableSpace (Vec d))
instance pointBorel : BorelSpace G.Point := inferInstanceAs (BorelSpace (Vec d))

def pointVolume : Measure G.Point := (volume : Measure (Vec d))
def pointBox : Set G.Point := G.ofVec.symm ⁻¹' cell d

lemma pointBox_meas : MeasurableSet G.pointBox := measurableSet_cell d

theorem pointVolume_left (g : G.Point) :
    MeasurePreserving (fun x => g*x) G.pointVolume G.pointVolume := G.volume_left (G.ofVec.symm g)

theorem pointVolume_right (g : G.Point) :
    MeasurePreserving (fun x => x*g) G.pointVolume G.pointVolume := G.volume_right (G.ofVec.symm g)

instance countable_lattice : Countable G.lattice := by
  let f := fun g : G.lattice => fun i : Fin d => ⌊G.ofVec.symm g.val i⌋
  apply Function.Injective.countable (f := f)
  intro a b he
  apply Subtype.ext
  apply G.ofVec.symm.injective
  funext i
  have ha : integral (G.ofVec.symm a.val) := a.property
  have hb : integral (G.ofVec.symm b.val) := b.property
  obtain ⟨u,hu⟩ := ha i
  obtain ⟨v,hv⟩ := hb i
  have h := congrFun he i
  simp only [f,hu,hv,Int.floor_intCast] at h
  rw [hu,hv,h]

instance countable_lattice_op : Countable G.lattice.op := by
  let f := fun b : G.lattice.op => (⟨b.val.unop,Subgroup.mem_op.mp b.property⟩ : G.lattice)
  exact Function.Injective.countable (f := f) (fun _ _ h =>
    Subtype.ext (MulOpposite.unop_injective (congrArg Subtype.val h)))

instance invariant_lattice : SMulInvariantMeasure G.lattice.op G.Point G.pointVolume where
  measure_preimage_smul g _ hs := (G.pointVolume_right g.val.unop).measure_preimage
    hs.nullMeasurableSet

theorem fundamental_right :
    IsFundamentalDomain G.lattice.op G.pointBox G.pointVolume := by
  apply IsFundamentalDomain.mk' G.pointBox_meas.nullMeasurableSet
  intro x
  obtain ⟨y,he,hy⟩ := G.fundamental (G.ofVec.symm x)
  obtain ⟨a,ha,rfl⟩ := equiv_iff.mp he
  let b : G.lattice.op := ⟨MulOpposite.op (G.ofVec a),Subgroup.mem_op.mpr ha⟩
  refine ⟨b,(cell_mem _).mpr hy,?_⟩
  intro c hc
  have heq : G.ofVec.symm (c • x) = G.ofVec.symm (b • x) := by
    have hi (u : G.lattice.op) : G.EquivMod (G.ofVec.symm x) (G.ofVec.symm (u • x)) :=
      G.equiv_mul (a := G.ofVec.symm u.val.unop) (Subgroup.mem_op.mp u.property) _
    exact G.box_unique ((cell_mem _).mp hc) hy ((hi c).symm.trans (hi b))
  apply Subtype.ext
  apply MulOpposite.unop_injective
  apply mul_left_cancel (a := x)
  exact G.ofVec.symm.injective heq

lemma fundamental_shift (g : G.Point) : IsFundamentalDomain G.lattice.op
    ((fun x => g * x) ⁻¹' G.pointBox) G.pointVolume := by
  apply G.fundamental_right.preimage_of_equiv (G.pointVolume_left g).quasiMeasurePreserving
    (Function.bijective_id (α := G.lattice.op))
  intro b x
  exact (mul_assoc g x b.val.unop).symm

theorem haar_invariant (g : Vec d) :
    MeasurePreserving (G.leftAction g) G.haar G.haar := by
  have hm := (G.continuous_leftAction g).measurable
  refine ⟨hm,?_⟩
  ext S hs
  let A := (QuotientGroup.mk : G.Point → G.Space) ⁻¹' S
  have hA : MeasurableSet A := QuotientGroup.continuous_mk.measurable hs
  have hfix (u : G.lattice.op) : (fun x => u • x) ⁻¹' A = A := by
    ext x
    exact iff_of_eq (congrArg (fun q => q ∈ S)
      (QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.mp u.property)))
  let T := fun x : G.Point => G.ofVec g * x
  have hfix' (u : G.lattice.op) : (fun x => u • x) ⁻¹' (T ⁻¹' A) = T ⁻¹' A := by
    calc
      _ = T ⁻¹' ((fun x => u • x) ⁻¹' A) := by
        ext x
        exact iff_of_eq (congrArg (fun y => y ∈ A) (mul_assoc (G.ofVec g) x u.val.unop).symm)
      _ = _ := by rw [hfix]
  have he := G.fundamental_right.measure_set_eq (G.fundamental_shift (G.ofVec g))
    ((G.pointVolume_left (G.ofVec g)).measurable hA) hfix'
  have hpre := (G.pointVolume_left (G.ofVec g)).measure_preimage
    (hA.inter G.pointBox_meas).nullMeasurableSet
  rw [Set.preimage_inter] at hpre
  rw [Measure.map_apply hm hs,haar,
    Measure.map_apply G.project_continuous.measurable (hm hs),
    Measure.map_apply G.project_continuous.measurable hs,cellMeasure,
    Measure.restrict_apply (G.project_continuous.measurable (hm hs)),
    Measure.restrict_apply (G.project_continuous.measurable hs)]
  exact he.trans hpre

#print axioms fundamental_right
#print axioms haar_invariant
end Cyclic.Orders.Nil.Model
