import OrdersRecloseFiber

/-! The only labels charged are two integer
discrepancies and four entries of the coarse alphabet.
Neither the varied parameter nor the top coordinate list
appears in the count. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Gowers
open NearFour.Exact (center center_circle center_unique chi_center_le)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
variable {p n : ℕ} [NeZero p] {D : ZMod p → Prop} {S : Finset (ZMod p)}
open NearFour (Vec)
open NearFour.Exact.KernelGrid (cast)
open Capacity (offsets offsets_card in_offsets)
open Coord (integral)
variable {V : Type} [AddCommGroup V] {X : Type} {j r s m : ℕ} {Z : Finset V}


def diffs (Z : Finset V) := Z + Z - Z - Z

lemma diffs_mem {a b c d : V} (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hd : d ∈ Z) :
    a+b-c-d ∈ diffs Z :=
  sub_mem_sub (sub_mem_sub (add_mem_add ha hb) hc) hd

lemma diffs_card (hz : Z.card ≤ 2^j) : (diffs Z).card ≤ 2^(4*j) := by
  unfold diffs
  refine card_sub_le.trans ((Nat.mul_le_mul
    (card_sub_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul hz hz)) hz)) hz).trans ?_)
  rw [show 4*j=j+j+j+j by omega]
  simp only [pow_add,le_refl]

abbrev Labels (r s n : ℕ) (Z : Finset V) :=
  ↥(offsets r n) × ↥(offsets s n) × ↥(diffs Z)

def labelCost (r s n j : ℕ) := (n+2)*r+((n+2)*s+4*j)

lemma label_count (hz : Z.card ≤ 2^j) :
    Fintype.card (Labels r s n Z) ≤ 2^(labelCost r s n j) := by
  rw [labelCost,pow_add,pow_add _ ((n+2)*s)]
  simp only [Labels,Fintype.card_prod,Fintype.card_coe]
  exact Nat.mul_le_mul offsets_card (Nat.mul_le_mul offsets_card (diffs_card hz))

lemma label_of_discrepancy {w : Vec r} (hi : integral w) (hb : ‖w‖ ≤ 2^n) :
    ∃ z ∈ offsets r n, cast r z = w := by
  obtain ⟨z,rfl⟩ := NearFour.Exact.KernelGrid.cast_surj hi
  refine ⟨z,in_offsets _ (fun i => ?_),rfl⟩
  have ht : |(z i : ℝ)| ≤ 2^n := (Coord.abs_coord_le (cast r z) i).trans hb
  exact_mod_cast ht

#print axioms diffs_card
#print axioms label_count
#print axioms label_of_discrepancy

end Cyclic.Orders.Joint.Reclose
end
