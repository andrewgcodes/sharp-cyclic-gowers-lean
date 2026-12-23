import OrdersBalanceProduct
import OrdersDenomHaar
import OrdersDescentLift

/-! The step is fixed across the whole menu. No upper bound on
the cardinality, dimensions or decoder constants is required. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d p s : ℕ} {G : Model d}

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

structure Entry (s : ℕ) where
  dim : ℕ
  model : Model dim
  step : model.step = s-1
  readout : model.Readout
  unit : ∀ x, ‖readout x‖ ≤ 1

namespace Entry

def term [NeZero p] (A : Entry s) (g : Cycle A.model p) : ZMod p → ℂ :=
  Regular.pull A.model g.rep A.readout

lemma bound [NeZero p] (A : Entry s) (g : Cycle A.model p) (x : ZMod p) :
    ‖A.term g x‖ ≤ 1 := A.unit _

def baseModel (s : ℕ) : Model 0 where
  step := s-1
  w := fun i => Fin.elim0 i
  positive i := Fin.elim0 i
  degree i := Fin.elim0 i
  sorted := fun {i} => Fin.elim0 i
  mul := fun x y => x+y
  assoc := add_assoc
  ordered := fun _ _ _ => rfl
  law i := Fin.elim0 i
  mul_integral := fun _ _ i => Fin.elim0 i

def start (s : ℕ) : Entry s := ⟨0,baseModel s,rfl,0,fun _ => by simp⟩

def initial (s p : ℕ) : Cycle (start s).model p :=
  ⟨fun _ => 0,(start s).model.curve_const _,rfl,fun _ _ _ => .refl _⟩

open Interleaved
variable (M : Bool → Entry s)

def joint := Interleaved.model (fun i => (M i).model)

lemma joint_step : (joint M).step = s-1 := by
  change univ.sup (fun i => (M i).model.step) = _
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (M i).step.le
  exact (M false).step.symm.le.trans (Finset.le_sup
    (f := fun i => (M i).model.step) (Finset.mem_univ false))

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

def component (i : Bool) : (joint M).Readout where
  toFun x := (M i).readout ((projection (fun j => (M j).model) i).induced x)
  continuous_toFun := by
    apply (M i).readout.continuous.comp
    apply Model.Hom.continuous_induced
    exact continuous_pi fun j => continuous_apply _

lemma component_term [NeZero p] (g : ∀ i, Cycle (M i).model p) (i : Bool) (x : ZMod p) :
    component M i ((joint M).project ((combine M g).rep x)) = (M i).term (g i) x := by
  change (M i).readout ((M i).model.project (read (fun j => (M j).model)
    (pack (fun j => (M j).model) (fun j => (g j).path x.val)) i)) = _
  rw [read_pack]
  rfl

end Entry
#print axioms cycle_of_linear
#print axioms Entry.component_term
end Cyclic.Orders.Nil.Balance
end
