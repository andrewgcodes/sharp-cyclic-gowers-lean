import OrdersCrossingCallBox

/-! The number of progression generators depends only
on the length of the recorded history. The two lengths
of each sampled progression share one upper bound. -/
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
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}
variable {m J : ℕ} {s : History p}


def generators : History p → Finset (ZMod p)
  | [] => ∅
  | (d,q)::s => sources d q ∪ generators s

lemma generators_card (s : History p) : (generators s).card ≤ 7*s.length := by
  induction s with
  | nil => simp [generators]
  | cons z s ih =>
    obtain ⟨d,q⟩ := z
    rw [generators,List.length_cons]
    exact (card_union_le _ _).trans
      ((Nat.add_le_add (sources_card d q) ih).trans (by omega))

lemma generator_split (h : ∀ z ∈ generators ((d,q)::s), z ∈ Set.range U) :
    recorded U d q ∧ ∀ z ∈ generators s, z ∈ Set.range U := by
  rw [generators] at h
  exact ⟨fun z hz => h z (mem_union_left _ hz),fun z hz => h z (mem_union_right _ hz)⟩

lemma sizes_split (h : requiredSize (s.length+1) m J ≤ 2^L) :
    filterLength m ≤ 2^L ∧ sampleLength m (J+J) ≤ 2^L ∧
      requiredSize s.length (moveCost m) (J+J) ≤ 2^L := by
  rw [requiredSize,max_le_iff] at h
  refine ⟨le_trans ?_ h.1,h⟩
  unfold filterLength sampleLength
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms generators_card
#print axioms generator_split
#print axioms sizes_split

end Cyclic.Orders.Joint.Crossing
end
