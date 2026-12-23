import OrdersResidueCoarse

/-! Count the possible coarse triples before any choice
of representatives. Their logarithmic size depends only on
the original dimension and the final cutoff. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open NearFour.ShortGrid (Coeff)
open Joint.Capacity (offsets in_offsets offsets_card)
variable {C K : ℕ}

def dictionary (d c : ℕ) :=
  let S := offsets d c
  S ×ˢ (S ×ˢ S)

lemma dict_size (d c : ℕ) : (dictionary d c).card ≤ 2^(3*((c+2)*d)) := by
  simp only [dictionary,card_product]
  have hh := offsets_card (r:=d) (n:=c)
  apply (Nat.mul_le_mul hh (Nat.mul_le_mul hh hh)).trans_eq
  rw [← pow_add,← pow_add]
  congr 1
  omega

lemma dict_mem (A : Joint.Chart.Data n K (2^C) X) (x : Point (ZMod p)) :
    tags A.coarse x ∈ dictionary d (C*9) := by
  have he (z : ZMod p) : A.coarse z ∈ offsets d (C*9) := by
    apply in_offsets
    intro i
    rw [pow_mul]
    exact (A.parts.large z i).trans_eq (by push_cast;rfl)
  exact mem_product.mpr ⟨he _,mem_product.mpr ⟨he _,he _⟩⟩

theorem image_size (A : Joint.Chart.Data n K (2^C) X) {G : Type}
    (g : Point (Coeff d) → G) :
    (Cube.values (g ∘ tags A.coarse)).card ≤ 2^(3*((C*9+2)*d)) := by
  have hh : Cube.values (g ∘ tags A.coarse) ⊆ (dictionary d (C*9)).image g := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (dict_mem A x)
  exact (card_le_card hh).trans (card_image_le.trans (dict_size _ _))

#print axioms image_size
end Refine
end Cyclic.Orders.Joint.Response
end
