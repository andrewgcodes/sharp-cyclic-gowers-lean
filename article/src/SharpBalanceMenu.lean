import SharpBalanceDefs
import SharpControlProjectionPull
import LinkProduct

/-! Finite readout lists. A member of a list includes its model and
its continuous unit-disk test. Only the orbit is chosen afterwards. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

theorem Cycle.polynomial [NeZero p] (g : Cycle G p) : G.Polynomial g.rep := by
  intro a x h
  refine ⟨_,g.curve.cube x.val (fun i => (h i).val),fun w => g.periodic _ _ ?_⟩
  simp [affine]

theorem cycle_of_linear [NeZero p] {a : Vec d} (ha : G.Linear p a) :
    ∃ g : Cycle G p, ∀ x, G.EquivMod (g.rep x) (G.orbit a x) := by
  obtain ⟨q,hq,he⟩ := ha.polynomial.lift_zmod
  have hz : integral (G.inv (q 0)) := by
    have h := he 0
    change integral (G.mul (G.inv (q 0)) _) at h
    simpa [Model.orbit] using h
  let u n := G.mul (q n) (G.inv (q 0))
  have hu (n) : G.EquivMod (u n) (G.orbit (N := p) a (n : ZMod p)) :=
    (G.equiv_mul hz _).symm.trans (he n)
  have ht (n m : ℤ) (h : (n:ZMod p) = m) : G.EquivMod (u n) (u m) :=
    (hu n).trans (by rw [h];exact (hu m).symm)
  refine ⟨⟨u,hq.mul (G.curve_const _),G.mul_inv _,ht⟩,fun x => ?_⟩
  change G.EquivMod (u x.val) (G.orbit a x)
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hu x.val

structure Entry where
  dim : ℕ
  model : Model dim
  readout : Regular.Readout model
  unit : ∀ x, ‖readout x‖ ≤ 1

namespace Entry

def term [NeZero p] (A : Entry) (g : Cycle A.model p) : ZMod p → ℂ :=
  Regular.pull A.model g.rep A.readout

lemma bound [NeZero p] (A : Entry) (g : Cycle A.model p) (x : ZMod p) :
    ‖A.term g x‖ ≤ 1 := A.unit _

def baseModel : Model 0 where
  w := fun i => Fin.elim0 i
  positive i := Fin.elim0 i
  degree i := Fin.elim0 i
  sorted := fun {i} => Fin.elim0 i
  mul := fun x y => x+y
  assoc := add_assoc
  ordered := fun _ _ _ => rfl
  law i := Fin.elim0 i
  mul_integral := fun _ _ i => Fin.elim0 i

def start : Entry := ⟨0,baseModel,0,fun _ => by simp⟩

def initial (p : ℕ) : Cycle start.model p :=
  ⟨fun _ => 0,start.model.curve_const _,rfl,fun _ _ _ => .refl _⟩

open Interleaved
variable (M : Bool → Entry)

def joint := Interleaved.model (fun i => (M i).model)

def combine (g : ∀ i, Cycle (M i).model p) : Cycle (joint M) p where
  path := fun n => pack (fun i => (M i).model) (fun i => (g i).path n)
  curve := by
    unfold Model.Curve
    refine all_keys (fun i => (M i).model) ?_
    intro i j
    simpa only [joint,Interleaved.model,weight_key,pack_key] using (g i).curve j
  zero := by
    apply ext_read (fun i => (M i).model)
    intro i
    rw [read_pack,(g i).zero]
    rfl
  periodic := fun x y h => equiv_pack (fun i => (M i).model) (fun i => (g i).periodic x y h)

def component (i : Bool) : Regular.Readout (joint M) where
  toFun x := (M i).readout (Transfer.quotientMap (projection (fun j => (M j).model) i) x)
  continuous_toFun := by
    apply (M i).readout.continuous.comp
    apply Transfer.quotientMap_continuous
    exact continuous_pi fun j => continuous_apply _

lemma component_term [NeZero p] (g : ∀ i, Cycle (M i).model p) (i : Bool) (x : ZMod p) :
    component M i ((joint M).project ((combine M g).rep x)) = (M i).term (g i) x := by
  change (M i).readout ((M i).model.project (read (fun j => (M j).model)
    (pack (fun j => (M j).model) (fun j => (g j).path x.val)) i)) = _
  rw [read_pack]
  rfl

end Entry
#print axioms cycle_of_linear
#print axioms Cycle.polynomial
#print axioms Entry.component_term
end Cyclic.Sharp.Balance
end
