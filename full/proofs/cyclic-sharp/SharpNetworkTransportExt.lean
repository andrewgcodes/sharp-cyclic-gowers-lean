import SharpNetworkTransportMatrix

/-! A unimodular change of the horizontal coordinates lifts with unchanged
cover label. In normalized coordinates each label fibre is translated. -/

noncomputable section
namespace Cyclic.Sharp.Thick.Transport
open Finset MeasureTheory Split Ext
open scoped Classical Matrix ENNReal
set_option autoImplicit false
variable {d m r s : ℕ} {M N : Matrix (Fin m) (Fin d) ℤ}

namespace Change
variable (L : Change M N)

def onExt (x : Ext M) : Ext N := lift N (L.realMap (rep x.base),x.label)

lemma onExt_lift (a : RealSpace d) (k : Z m) :
    L.onExt (lift M (a,k)) = lift N (L.realMap a,k) := by
  have he := congrArg L.realMap (split_rep a)
  rw [map_add,real_cast] at he
  have hs := lift_shift N (L.realMap (rep (torus a))) (k - M *ᵥ floorTuple a) (L.lin (floorTuple a))
  rw [L.compat,sub_add_cancel] at hs
  rw [onExt,lift_base,lift_label]
  conv_rhs => rw [← he]
  exact hs.symm

lemma left_inverse (x : Ext M) : L.rev.onExt (L.onExt x) = x := by
  change L.rev.onExt (lift N (L.realMap (rep x.base),x.label)) = x
  rw [onExt_lift,L.real_inverse,lift_rep]

def equiv : Ext M ≃+ Ext N where
  toFun := L.onExt
  invFun := L.rev.onExt
  left_inv := L.left_inverse
  right_inv := L.rev.left_inverse
  map_add' := by
    intro x y
    obtain ⟨⟨a,k⟩,rfl⟩ := lift_surjective M x
    obtain ⟨⟨b,l⟩,rfl⟩ := lift_surjective M y
    rw [← map_add,Prod.mk_add_mk,onExt_lift,onExt_lift,onExt_lift,map_add,
      ← map_add (lift N),Prod.mk_add_mk]

lemma equiv_lift (a : RealSpace d) (k : Z m) :
    L.equiv (lift M (a,k)) = lift N (L.realMap a,k) := L.onExt_lift _ _

def torMap : Torus d →+ Torus d :=
  AddMonoidHom.mk' (fun a => torus (L.realMap (rep a))) (by
    intro x y
    exact congrArg Ext.base (map_add L.equiv (Ext.mk M x 0) (Ext.mk M y 0)) |>.trans (add_base _ _))

lemma torMap_real (a : RealSpace d) : L.torMap (torus a) = torus (L.realMap a) :=
  congrArg Ext.base (L.equiv_lift a 0)

lemma torMap_measurable : Measurable L.torMap :=
  (measurable_torus _).comp
    (L.realMap.continuous_of_finiteDimensional.measurable.comp (measurable_rep _))

lemma torMap_haar : MeasurePreserving L.torMap (haar d) (haar d) := by
  have hm := L.torMap_measurable
  have hs : Function.Surjective L.torMap := by
    intro a
    refine ⟨torus (L.rev.realMap (rep a)),?_⟩
    rw [L.torMap_real,show L.realMap (L.rev.realMap (rep a)) = rep a from L.rev.real_inverse _,torus_rep]
  let _ : IsProbabilityMeasure ((haar d).map L.torMap) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  let _ : ((haar d).map L.torMap).IsAddLeftInvariant :=
    isAddLeftInvariant_map L.torMap.toAddHom hm hs
  exact ⟨hm,unique_prob _ _⟩

def shift (a : Torus d) : Z m := N *ᵥ floorTuple (L.realMap (rep a))

lemma equiv_mk (a : Torus d) (l : Z m) :
    L.equiv (Ext.mk M a l) = Ext.mk N (L.torMap a) (l - L.shift a) := rfl

theorem preserving : MeasurePreserving L.equiv (μ M) (μ N) := by
  let c := Measure.count (α := Z m)
  let f := fun x : Torus d => fun l : Z m => l - L.shift x
  have hm : Measurable L.shift :=
    (measurable_matrix N).comp ((measurable_floorTuple _).comp
      (L.realMap.continuous_of_finiteDimensional.measurable.comp (measurable_rep _)))
  have hf : Measurable (Function.uncurry f) := measurable_snd.sub (hm.comp measurable_fst)
  have hs := L.torMap_haar.skew_product hf (μc := c) (μd := c)
    (Filter.Eventually.of_forall (fun x => (measurePreserving_sub_right c (L.shift x)).map_eq))
  exact (measurePreserving_mk N).comp (hs.comp (measurePreserving_coords M))

lemma preserving_symm : MeasurePreserving L.equiv.symm (μ N) (μ M) := L.rev.preserving

lemma sums {f : Ext M → ℂ} (hs : ∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2))
    (hb : ∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1) (a : Torus d) :
    Summable (fun l => ‖f (L.equiv.symm (Ext.mk N a l))‖^2) ∧
      (∑' l, ‖f (L.equiv.symm (Ext.mk N a l))‖^2) ≤ 1 := by
  let e := Equiv.subRight (L.rev.shift a)
  exact ⟨e.summable_iff.mpr (hs (L.rev.torMap a)),
    (e.tsum_eq (fun l => ‖f (Ext.mk M (L.rev.torMap a) l)‖^2)).trans_le (hb _)⟩

#print axioms equiv_lift
#print axioms preserving
#print axioms sums
end Change
end Cyclic.Sharp.Thick.Transport
end
