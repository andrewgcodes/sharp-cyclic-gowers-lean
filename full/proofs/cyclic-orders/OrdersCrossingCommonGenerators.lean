import OrdersCrossingAllCalls

/-! Choose one list of generators for the history, the
translated diagonal, the corner anchor and the clock origin.
Repeated values need only be listed once. -/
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
open Cyclic.Orders.Flag (Word)
open Cyclic.Orders.Flag.Removal (masked)
variable {c : X p (r+1)}


lemma enumerate_offsets (S : Finset (ZMod p)) :
    ∃ V : Fin S.card → ZMod p, ∀ z ∈ S, z ∈ Set.range V := by
  let σ : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun i => (σ.symm i).val,?_⟩
  intro z hz
  exact ⟨σ ⟨z,hz⟩,congrArg Subtype.val (σ.symm_apply_apply ⟨z,hz⟩)⟩

theorem common_generators (hs : s.length = r+1) (a : X p (r+2))
    (c : X p (r+1)) (z : ZMod p) :
    ∃ e ≤ 9*r+11, ∃ U : Fin e → ZMod p,
      (∀ u ∈ generators s, u ∈ Set.range U) ∧
      (∀ i, a i ∈ Set.range U) ∧ (∀ i, c i ∈ Set.range U) ∧ z ∈ Set.range U := by
  let S := insert z (generators s ∪ univ.image a ∪ univ.image c)
  have ha : (univ.image a).card ≤ r+2 :=
    card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])
  have hc : (univ.image c).card ≤ r+1 :=
    card_image_le.trans_eq (by rw [card_univ,Fintype.card_fin])
  have hu : (generators s ∪ univ.image a).card ≤ 7*s.length + (r+2) :=
    (card_union_le _ _).trans (Nat.add_le_add (generators_card s) ha)
  have hv : S.card ≤ 9*r+11 := by
    unfold S
    refine (card_insert_le _ _).trans ?_
    have ht := (card_union_le (generators s ∪ univ.image a) (univ.image c)).trans
      (Nat.add_le_add hu hc)
    omega
  obtain ⟨U,hU⟩ := enumerate_offsets S
  refine ⟨S.card,hv,U,?_,?_,?_,hU _ (mem_insert_self _ _)⟩
  · exact fun u h => hU _ (mem_insert_of_mem (mem_union_left _ (mem_union_left _ h)))
  · exact fun i => hU _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _
      (mem_image_of_mem a (mem_univ i)))))
  exact fun i => hU _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem c (mem_univ i))))

#print axioms enumerate_offsets
#print axioms common_generators

end Cyclic.Orders.Joint.Crossing
end
