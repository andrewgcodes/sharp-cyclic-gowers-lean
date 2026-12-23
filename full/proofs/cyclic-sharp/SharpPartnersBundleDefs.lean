import SharpCoordExtGroup

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false

/-- The quotient of ℝᵏ × G by the graph of τ, in fundamental-cell
coordinates. All twists are recorded by the same horizontal carry. -/
def Bundle {k : ℕ} {G : Type} [AddCommGroup G] (_τ : Z k →+ G) := Torus k × G

namespace Bundle
variable {k r n : ℕ} {G : Type} [AddCommGroup G] {τ : Z k →+ G}

open Ext (carry floorTuple torus rep)

def mk (τ : Z k →+ G) (a : Torus k) (b : G) : Bundle τ := (a,b)
def base (x : Bundle τ) : Torus k := Prod.fst x
def label (x : Bundle τ) : G := Prod.snd x

@[simp] lemma mk_base (τ : Z k →+ G) (a : Torus k) (b : G) : (mk τ a b).base = a := rfl
@[simp] lemma mk_label (τ : Z k →+ G) (a : Torus k) (b : G) : (mk τ a b).label = b := rfl
@[simp] lemma mk_eta (x : Bundle τ) : mk τ x.base x.label = x := rfl
@[ext] lemma ext {x y : Bundle τ} (ha : x.base = y.base) (hb : x.label = y.label) : x = y :=
  Prod.ext ha hb

instance : Zero (Bundle τ) := ⟨mk τ 0 0⟩
instance : Add (Bundle τ) := ⟨fun x y =>
  mk τ (x.base+y.base) (x.label+y.label-τ (carry x.base y.base))⟩
instance : Neg (Bundle τ) := ⟨fun x =>
  mk τ (-x.base) (-x.label + τ (carry (-x.base) x.base))⟩

@[simp] lemma zero_base : (0 : Bundle τ).base = 0 := rfl
@[simp] lemma zero_label : (0 : Bundle τ).label = 0 := rfl
@[simp] lemma add_base (x y : Bundle τ) : (x+y).base = x.base+y.base := rfl
@[simp] lemma add_label (x y : Bundle τ) :
    (x+y).label = x.label+y.label-τ (carry x.base y.base) := rfl
@[simp] lemma neg_base (x : Bundle τ) : (-x).base = -x.base := rfl
@[simp] lemma neg_label (x : Bundle τ) : (-x).label = -x.label+τ (carry (-x.base) x.base) := rfl

instance : AddCommGroup (Bundle τ) where
  add_assoc x y z := by
    apply ext
    · simp only [add_base,add_assoc]
    have he := congrArg τ (Ext.carry_cocycle x.base y.base z.base)
    simp only [map_add] at he
    simp only [add_label,add_base]
    rw [show x.label+y.label-τ (carry x.base y.base)+z.label-τ (carry (x.base+y.base) z.base) =
      x.label+y.label+z.label-(τ (carry x.base y.base)+τ (carry (x.base+y.base) z.base)) by abel,he]
    abel
  add_zero x := by apply ext <;> simp
  zero_add x := by apply ext <;> simp
  add_comm x y := by apply ext <;> simp [add_comm,Ext.carry_comm]
  neg_add_cancel x := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

def lift (τ : Z k →+ G) : ((Fin k → ℝ) × G) →+ Bundle τ :=
  AddMonoidHom.mk' (fun z => mk τ (torus z.1) (z.2 - τ (floorTuple z.1))) (by
    rintro ⟨x,g⟩ ⟨y,h⟩
    apply ext
    · exact Ext.torus_add x y
    simp only [Prod.fst_add,Prod.snd_add,mk_label,add_label,mk_base,Ext.floorTuple_add,map_add]
    abel)

def sectionRep (x : Bundle τ) := (rep x.base,x.label)
def lattice (τ : Z k →+ G) (n : Z k) := ((fun i => (n i:ℝ)),τ n)

variable (τ)

@[simp] lemma lift_base (x : Fin k → ℝ) (g : G) : (lift τ (x,g)).base = torus x := rfl
@[simp] lemma lift_label (x : Fin k → ℝ) (g : G) :
    (lift τ (x,g)).label = g-τ (floorTuple x) := rfl

@[simp] lemma lift_mk (a : Torus k) (g : G) : lift τ (rep a,g) = mk τ a g := by
  apply ext <;> simp

@[simp] lemma lift_sectionRep (z : Bundle τ) : lift τ (sectionRep z) = z := by simp [sectionRep]

lemma lift_surjective : Function.Surjective (lift τ) := fun x => ⟨_,lift_sectionRep τ x⟩

@[simp] lemma lift_lattice (n : Z k) : lift τ (lattice τ n) = 0 := by
  have he : floorTuple (fun i => (n i:ℝ)) = n := by ext i; simp [floorTuple]
  apply ext <;> simp [lattice,Ext.torus_int,he]

lemma lift_shift (z : (Fin k → ℝ) × G) (n : Z k) :
    lift τ (z+lattice τ n) = lift τ z := by simp

lemma restore (z : (Fin k → ℝ) × G) :
    sectionRep (lift τ z) + lattice τ (floorTuple z.1) = z := by
  rcases z with ⟨x,g⟩
  apply Prod.ext
  · ext i; simp [sectionRep,lattice,Ext.rep_torus]
  · simp [sectionRep,lattice]

lemma lift_eq_iff (z w : (Fin k → ℝ) × G) :
    lift τ z = lift τ w ↔ ∃ n, z = w+lattice τ n := by
  constructor
  · intro h
    refine ⟨floorTuple (z.1-w.1),?_⟩
    have h₀ : lift τ (z-w) = 0 := by rw [map_sub,h,sub_self]
    have he := restore τ (z-w)
    rw [h₀,show (sectionRep (0:Bundle τ)) = 0 by simp [sectionRep],zero_add] at he
    rw [Prod.fst_sub] at he
    rw [he]
    abel
  · rintro ⟨n,rfl⟩
    exact lift_shift _ _ _

lemma kernel : ((lift τ).ker : Set ((Fin k → ℝ) × G)) = Set.range (lattice τ) := by
  ext z
  rw [SetLike.mem_coe,AddMonoidHom.mem_ker,← map_zero (lift τ),lift_eq_iff]
  simp [Set.mem_range,eq_comm]

lemma section_add (x y : Bundle τ) :
    sectionRep (x+y) = sectionRep x+sectionRep y - lattice τ (carry x.base y.base) := by
  apply Prod.ext
  · ext i; simp only [sectionRep,add_base,Prod.fst_sub,Prod.fst_add,Pi.sub_apply,Pi.add_apply,
      lattice,Ext.carry_eq]; ring
  · rfl

variable [MeasurableSpace G]

instance : MeasurableSpace (Bundle τ) := inferInstanceAs (MeasurableSpace (Torus k × G))
instance [MeasurableSingletonClass G] : MeasurableSingletonClass (Bundle τ) :=
  inferInstanceAs (MeasurableSingletonClass (Torus k × G))

def μ (τ : Z k →+ G) (m : Measure G) : Measure (Bundle τ) := (haar k).prod m

instance (m : Measure G) [SFinite m] : SFinite (μ τ m) :=
  inferInstanceAs (SFinite ((haar k).prod m))

instance (m : Measure G) [SigmaFinite m] : SigmaFinite (μ τ m) :=
  inferInstanceAs (SigmaFinite ((haar k).prod m))

@[fun_prop] lemma measurable_base : Measurable (base (τ:=τ)) := measurable_fst
@[fun_prop] lemma measurable_label : Measurable (label (τ:=τ)) := measurable_snd

#print axioms lift
#print axioms kernel

end Bundle
end Cyclic.Sharp
end
