import SharpShortDefs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The measurable extension of the torus by the discrete frequency group.
We always use representatives in the half-open cell [0,1) in every coordinate. -/
noncomputable section
namespace Cyclic.Sharp
open MeasureTheory
open scoped Matrix
set_option autoImplicit false
variable {d m : ℕ}

def Ext (_M : Matrix (Fin m) (Fin d) ℤ) := Torus d × Z m

namespace Ext
variable {M : Matrix (Fin m) (Fin d) ℤ}

def mk (M : Matrix (Fin m) (Fin d) ℤ) (x : Torus d) (k : Z m) : Ext M := (x,k)
def base (x : Ext M) : Torus d := Prod.fst x
def label (x : Ext M) : Z m := Prod.snd x

@[simp] lemma mk_base (x : Torus d) (k : Z m) : (mk M x k).base = x := rfl
@[simp] lemma mk_label (x : Torus d) (k : Z m) : (mk M x k).label = k := rfl
@[simp] lemma mk_eta (x : Ext M) : mk M x.base x.label = x := rfl

@[ext] lemma ext {x y : Ext M} (hx : x.base = y.base) (hk : x.label = y.label) : x = y :=
  Prod.ext hx hk

def torus (a : Fin d → ℝ) : Torus d := fun i => (a i : UnitAddCircle)
def floorTuple (a : Fin d → ℝ) : Z d := fun i => ⌊a i⌋
def rep (x : Torus d) : Fin d → ℝ := fun i => (AddCircle.equivIco 1 0 (x i)).val
def carry (x y : Torus d) : Z d := floorTuple (rep x + rep y)

lemma rep_range (x : Torus d) (i : Fin d) : rep x i ∈ Set.Ico (0:ℝ) 1 := by
  simpa only [zero_add] using! (AddCircle.equivIco 1 0 (x i)).property

@[simp] lemma torus_rep (x : Torus d) : torus (rep x) = x :=
  funext fun _ => AddCircle.coe_equivIco

lemma torus_add (a b : Fin d → ℝ) : torus (a+b) = torus a + torus b :=
  funext fun _ => AddCircle.coe_add _ _ _

@[simp] lemma torus_zero : torus (0 : Fin d → ℝ) = 0 := by ext; simp [torus]

lemma torus_int (n : Z d) : torus (fun i => (n i:ℝ)) = 0 := by
  funext i
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨n i, by simp⟩

lemma rep_torus (a : Fin d → ℝ) (i : Fin d) :
    rep (torus a) i = a i - (floorTuple a i : ℝ) := by
  simpa only [div_one,mul_one,Int.fract] using! AddCircle.coe_equivIco_mk_apply (1:ℝ) (a i)

@[simp] lemma rep_zero : rep (0 : Torus d) = 0 := by
  funext i
  simpa [floorTuple] using rep_torus (0 : Fin d → ℝ) i

@[simp] lemma floor_rep (x : Torus d) : floorTuple (rep x) = 0 :=
  funext fun i => Int.floor_eq_zero_iff.mpr (rep_range x i)

lemma carry_eq (x y : Torus d) (i : Fin d) :
    (carry x y i : ℝ) = rep x i + rep y i - rep (x+y) i := by
  have h := rep_torus (rep x+rep y) i
  rw [torus_add,torus_rep,torus_rep,Pi.add_apply] at h
  rw [carry,h]
  ring

@[simp] lemma carry_zero (x : Torus d) : carry x 0 = 0 := by simp [carry]
@[simp] lemma zero_carry (x : Torus d) : carry 0 x = 0 := by simp [carry]
lemma carry_comm (x y : Torus d) : carry x y = carry y x := by rw [carry,add_comm,carry]

lemma carry_cocycle (x y z : Torus d) :
    carry x y + carry (x+y) z = carry y z + carry x (y+z) := by
  funext i
  apply Int.cast_injective (α := ℝ)
  simp only [Pi.add_apply,Int.cast_add,carry_eq,add_assoc]
  ring

lemma floorTuple_add (a b : Fin d → ℝ) :
    floorTuple (a+b) = floorTuple a + floorTuple b + carry (torus a) (torus b) := by
  funext i
  apply Int.cast_injective (α := ℝ)
  simp only [Pi.add_apply,Int.cast_add,carry_eq,← torus_add,rep_torus]
  ring

instance : Zero (Ext M) := ⟨mk M 0 0⟩
instance : Add (Ext M) := ⟨fun x y =>
  mk M (x.base + y.base) (x.label + y.label - M *ᵥ carry x.base y.base)⟩
instance : Neg (Ext M) := ⟨fun x =>
  mk M (-x.base) (-x.label + M *ᵥ carry (-x.base) x.base)⟩

@[simp] lemma zero_base : (0 : Ext M).base = 0 := rfl
@[simp] lemma zero_label : (0 : Ext M).label = 0 := rfl
@[simp] lemma add_base (x y : Ext M) : (x+y).base = x.base + y.base := rfl
@[simp] lemma add_label (x y : Ext M) :
    (x+y).label = x.label + y.label - M *ᵥ carry x.base y.base := rfl
@[simp] lemma neg_base (x : Ext M) : (-x).base = -x.base := rfl
@[simp] lemma neg_label (x : Ext M) :
    (-x).label = -x.label + M *ᵥ carry (-x.base) x.base := rfl

instance : AddCommGroup (Ext M) where
  add_assoc x y z := by
    apply ext
    · simp only [add_base, add_assoc]
    have h := congrArg (M.mulVec) (carry_cocycle x.base y.base z.base)
    simp only [Matrix.mulVec_add] at h
    simp only [add_label,add_base]
    abel_nf
    linear_combination (norm := abel) -h
  zero_add x := by apply ext <;> simp
  add_zero x := by apply ext <;> simp
  neg_add_cancel x := by apply ext <;> simp
  add_comm x y := by apply ext <;> simp [add_comm,carry_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

def lift (M : Matrix (Fin m) (Fin d) ℤ) : ((Fin d → ℝ) × Z m) →+ Ext M :=
  AddMonoidHom.mk' (fun u => mk M (torus u.1) (u.2 - M *ᵥ floorTuple u.1)) (by
    rintro ⟨a,k⟩ ⟨b,l⟩
    apply ext
    · exact torus_add _ _
    simp only [Prod.fst_add,Prod.snd_add,mk_label,add_label,mk_base,floorTuple_add,Matrix.mulVec_add]
    abel)

variable (M)
@[simp] lemma lift_base (a : Fin d → ℝ) (k : Z m) : (lift M (a,k)).base = torus a := rfl
@[simp] lemma lift_label (a : Fin d → ℝ) (k : Z m) :
    (lift M (a,k)).label = k - M *ᵥ floorTuple a := rfl

@[simp] lemma lift_mk (x : Torus d) (k : Z m) : lift M (rep x,k) = mk M x k := by
  apply ext <;> simp

@[simp] lemma lift_rep (x : Ext M) : lift M (rep x.base,x.label) = x := by simp

lemma lift_surjective : Function.Surjective (lift M) := fun x => ⟨_,lift_rep M x⟩

lemma lift_shift (a : Fin d → ℝ) (k : Z m) (n : Z d) :
    lift M (a+(fun i => (n i:ℝ)), k + M *ᵥ n) = lift M (a,k) := by
  have h : floorTuple (a+(fun i => (n i:ℝ))) = floorTuple a+n :=
    funext fun i => Int.floor_add_intCast _ _
  apply ext
  · simp [torus_add,torus_int]
  rw [lift_label,lift_label,h,Matrix.mulVec_add]
  abel

instance : MeasurableSpace (Ext M) :=
  inferInstanceAs (MeasurableSpace (Torus d × Z m))
instance : MeasurableSingletonClass (Ext M) :=
  inferInstanceAs (MeasurableSingletonClass (Torus d × Z m))

def μ : Measure (Ext M) := (haar d).prod (Measure.count (α := Z m))

instance : SigmaFinite (μ M) :=
  inferInstanceAs (SigmaFinite ((haar d).prod (Measure.count (α := Z m))))

@[fun_prop] lemma measurable_base : Measurable (base (M := M)) :=
  (measurable_fst : Measurable (Prod.fst : Torus d × Z m → Torus d))
@[fun_prop] lemma measurable_label : Measurable (label (M := M)) :=
  (measurable_snd : Measurable (Prod.snd : Torus d × Z m → Z m))
@[fun_prop] lemma measurable_rep (d : ℕ) : Measurable (rep (d := d)) :=
  measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply i))

#print axioms carry_cocycle
#print axioms lift_shift
#print axioms lift_surjective
end Ext
end Cyclic.Sharp
