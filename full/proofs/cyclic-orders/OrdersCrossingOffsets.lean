import OrdersCrossingRawSignal
import OrdersCoefficientsFlagBox

/-! Every bounded multiple of a listed generator belongs to
the same integer box. Adding two offsets requires only one
more bit, even if some generators are repeated. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}


lemma box_sum (ha : InBox U L a) (hb : InBox U L b) :
    InBox U (L+1) (a+b) := by
  simpa only [sub_neg_eq_add] using box_sub ha (box_neg hb)

lemma listed_multiple (ha : a ∈ Set.range U) {l : ℕ} (hl : l ≤ 2^L) :
    InBox U L ((l:ZMod p)*a) := by
  obtain ⟨i,rfl⟩ := ha
  refine ⟨fun j => if i=j then (l:ℤ) else 0,?_,?_⟩
  · intro j
    by_cases h : i = j
    · simpa only [if_pos h,Int.natAbs_natCast] using hl
    · simp [h]
  · rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [Ne.symm hj])]
    simp

lemma listed (ha : a ∈ Set.range U) : InBox U L a := by
  simpa only [Nat.cast_one,one_mul] using
    (listed_multiple ha (Nat.one_le_pow L 2 (by decide)))

def Along (U : Fin e → ZMod p) (L : ℕ) (x y a b : ZMod p) :=
  ∃ z, InBox U L z ∧ ((a = z ∧ b = z) ∨ (a = z+x ∧ b = z+y))

lemma Along.fixed (ha : InBox U L a) : Along U L x y a a :=
  ⟨a,ha,Or.inl ⟨rfl,rfl⟩⟩

lemma Along.moving (ha : InBox U L a) : Along U L x y (a+x) (a+y) :=
  ⟨a,ha,Or.inr ⟨rfl,rfl⟩⟩

#print axioms box_sum
#print axioms listed_multiple
#print axioms listed
#print axioms Along.fixed
#print axioms Along.moving

end Cyclic.Orders.Joint.Crossing
end
