import OrdersNetworkPairModel
import OrdersNetworkFibre

/-! Projections of the paired homogeneous space. The two real points
are jointly determined modulo the paired lattice by their two cosets. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

theorem left_strict : Model.Strict (left G) := by
  refine ⟨left_continuous G,?_,?_⟩
  · exact fun n x h => ⟨_,(diag G).level n x h,diag_left G x⟩
  exact fun x h => ⟨_,(diag G).lattice x h,diag_left G x⟩

theorem right_strict : Model.Strict (right G) := by
  refine ⟨right_continuous G,?_,?_⟩
  · exact fun n x h => ⟨_,(diag G).level n x h,diag_right G x⟩
  exact fun x h => ⟨_,(diag G).lattice x h,diag_right G x⟩

theorem integral_iff (x : Vec (dim G)) :
    integral x ↔ integral ((left G).toFun x) ∧ integral ((right G).toFun x) := by
  refine ⟨fun hx => ⟨(left G).lattice x hx,(right G).lattice x hx⟩,?_⟩
  rintro ⟨hl,hr⟩
  simpa only [pack_eta] using pack_integral G hl hr

theorem equiv_iff (x y : Vec (dim G)) :
    (H G).EquivMod x y ↔ G.EquivMod ((left G).toFun x) ((left G).toFun y) ∧
      G.EquivMod ((right G).toFun x) ((right G).toFun y) := by
  rw [Model.EquivMod,integral_iff,Model.Hom.mul,Model.Hom.mul,Model.Hom.inv,Model.Hom.inv]
  rfl

def fst := (left G).onSpace
def snd := (right G).onSpace

@[simp] lemma fst_project (x : Vec (dim G)) :
    fst G ((H G).project x) = G.project ((left G).toFun x) := rfl

@[simp] lemma snd_project (x : Vec (dim G)) :
    snd G ((H G).project x) = G.project ((right G).toFun x) := rfl

lemma fst_continuous : Continuous (fst G) := (left G).onSpace_continuous (left_continuous G)
lemma snd_continuous : Continuous (snd G) := (right G).onSpace_continuous (right_continuous G)

lemma fst_action (x : Vec (dim G)) (z : (H G).Space) :
    fst G ((H G).leftAction x z) = G.leftAction ((left G).toFun x) (fst G z) :=
  (left G).onSpace_action x z

lemma snd_action (x : Vec (dim G)) (z : (H G).Space) :
    snd G ((H G).leftAction x z) = G.leftAction ((right G).toFun x) (snd G z) :=
  (right G).onSpace_action x z

theorem fst_preserving : MeasurePreserving (fst G) (H G).haar G.haar :=
  (left G).onSpace_preserving (left_continuous G) (fun y => ⟨_,diag_left G y⟩)

theorem snd_preserving : MeasurePreserving (snd G) (H G).haar G.haar :=
  (right G).onSpace_preserving (right_continuous G) (fun y => ⟨_,diag_right G y⟩)

theorem joint_ext {x y : (H G).Space} (hl : fst G x = fst G y) (hr : snd G x = snd G y) :
    x = y := by
  obtain ⟨x,rfl⟩ := (H G).project_surjective x
  obtain ⟨y,rfl⟩ := (H G).project_surjective y
  exact (H G).project_eq.mpr ((equiv_iff G x y).mpr ⟨G.project_eq.mp hl,G.project_eq.mp hr⟩)

def joint (z : (H G).Space) := (fst G z,snd G z)

theorem joint_embedding : MeasurableEmbedding (joint G) :=
  ((fst_continuous G).prodMk (snd_continuous G)).measurable.measurableEmbedding
    fun _ _ h => joint_ext G (congrArg Prod.fst h) (congrArg Prod.snd h)

#print axioms left_strict
#print axioms right_strict
#print axioms joint_ext
#print axioms fst_preserving
#print axioms snd_preserving
end Cyclic.Orders.Nil.Pair
end
