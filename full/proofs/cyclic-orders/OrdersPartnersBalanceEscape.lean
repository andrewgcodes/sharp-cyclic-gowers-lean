import OrdersPartnersBalanceShift
import OrdersPartnersBalanceAffine
import SharpShortEscape

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

namespace Rarity.Horizontal

lemma pad_ne {k : Z (Size G)} (hk : k ≠ 0) : Trunc.pad G 2 k ≠ 0 := by
  intro h
  apply hk
  funext j
  simpa using congrFun h (Trunc.key G 2 j)

def test (G : Model d) (k : Z (Size G)) (hk : k ≠ 0) : Test G where
  k := 1
  pos := le_rfl
  le := by
    by_contra! hh
    apply hk
    funext i
    exact (hh.not_ge ((key_one G i).ge.trans (G.degree _))).elim
  l := Trunc.pad G 2 k
  ne := pad_ne hk
  support i hi := Trunc.pad_high G 2 _ (by have := G.positive i; omega)
  kills i j hij := by have := G.positive i; have := G.positive j; omega

lemma test_value (k : Z (Size G)) (hk : k ≠ 0) (g : Cycle G p) :
    (test G k hk).value g.path = pairing k (speed g) := by
  change pairing (Trunc.pad G 2 k) (lead 1 g.path) = _
  rw [Trunc.pairing_drop]
  simp only [lead,zero_add,g.zero,sub_zero]
  rfl

/-- The first layer of the pair may detect a skew second-layer
commutator. In this case all required exclusions live on the original
first layer and the escape estimate has no period threshold. -/
theorem skew_rare (L : Test (Pair.H G)) (hs : ¬Strong L) :
    Rare G (fun g h => L.value (g.pair h).path) := by
  intro ε hε
  obtain ⟨A,ha⟩ := correction_exists (weak_support L hs)
  obtain ⟨S,hS,hesc⟩ := Sharp.Balance.escape A ha.integral_form (weak_skew L hs ha) ε hε
  let T : S → Test G := fun a => test G a.val (hS _ a.property)
  refine ⟨univ.image T,0,?_⟩
  intro p _ _ g hg
  have htest (a : Z (Size G)) (ha : a ∈ S) : ¬∃ z : ℤ, pairing a (speed g) = z := by
    have hh := hg (T ⟨a,ha⟩) (mem_image_of_mem T (mem_univ _))
    simpa only [Test.hit,T,test_value] using hh
  have h := hesc p (speed g) (speed_integral g) htest (pairing (base L) (g.path 1))
    (pairing (side L) (lead 2 g.path))
  simpa only [weak_value g L hs ha,Int.cast_natCast] using! h

#print axioms skew_rare
end Rarity.Horizontal

end Cyclic.Orders.Nil.Balance
end
